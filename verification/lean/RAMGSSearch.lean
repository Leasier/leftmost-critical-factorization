import RAMGSStream
import RAMQuerySave

/-!
# Word programs for prefix comparison and root search

All symbol reads occur in `Cmp.body`, in the nonzero-fuel branch.
A root-search transition makes a comparison only when the four copies
would fit. The same shift program will be used in the text scan.
-/

namespace Leftmost.RAM.GSImpl

open GS Window PrimitiveOps

variable {I : Type} {C : Ctx I} {P : I → Prop} [DecidablePred P]

def selectTuple {u v : I → List Nat} (g : Test C P) (yes : Can C u) (no : Can C v) :
    Can C (fun i => if P i then u i else v i) :=
  Can.ite g (yes.on _) (no.on _)

def selectNum {f g : I → Nat} (test : Test C P) (yes : Num C f) (no : Num C g) :
    Num C (fun i => if P i then f i else g i) :=
  Num.ite test (yes.on _) (no.on _)

def Cmp.body : Impl Cmp.args Cmp.pre (fun a x => tag Cmp.args (Cmp.step a x))
    (fun _ _ => 0) := by
  intro k
  let C := context Cmp.args Cmp.pre (fun _ _ => 0) k
  have l : Num C (fun i => i.2.left) := Num.reg C 0 (fun _ => rfl)
  have r : Num C (fun i => i.2.right) := Num.reg C 1 (fun _ => rfl)
  have j : Num C (fun i => i.2.i) := Num.reg C 2 (fun _ => rfl)
  have f : Num C (fun i => i.2.fuel) := Num.reg C 3 (fun _ => rfl)
  have zero := Num.lit C 0
  have one := Num.lit C 1
  have done := zero.cons j
  have next := one.cons (((Can.input C).take 2).append ((j.add one).cons (f.sub one)))
  have same : Test C (fun i => i.1.w (i.2.left+i.2.i) = i.1.w (i.2.right+i.2.i)) :=
    (l.add j).sym (r.add j)
  refine Can.congr (selectTuple (f.eq zero) done (selectTuple same next done)) ?_
  intro i _
  dsimp only
  unfold Cmp.step
  split
  · rfl
  split <;> rfl

def Cmp.impl : Impl Cmp.args Cmp.pre Cmp.out Cmp.pot :=
  Impl.loop Cmp.bounded Cmp.law Cmp.body

def common_num (q : I → Query) {l r n m : I → Nat}
    (hl : Num C l) (hr : Num C r) (hn : Num C n) (hm : Num C m)
    (valid : ∀ i, C.ok i → ValidFrame (C.a i) (q i) (cmpStart (l i) (r i) (n i) (m i)))
    (paid : ∀ i, C.ok i → (common (C.a i).w (l i) (r i) (n i) (m i)).work ≤ C.budget i) :
    Num C (fun i => (common (C.a i).w (l i) (r i) (n i) (m i)).value) :=
  Cmp.impl.call (fun i => ⟨q i,l i,r i,m i,0,n i-m i⟩)
    (hl.cons (hr.cons (hm.cons (hn.sub hm)))) valid (Pay.of_le paid)

/- Compute the next start and retained length with a single scope test. -/
def move_next {s : I → Scope} {m start : I → Nat}
    (root : Num C (fun i => (s i).root)) (extent : Num C (fun i => (s i).extent))
    (len : Num C m) (pos : Num C start) :
    Can C (fun i => [start i + (move (s i) (m i)).step, (move (s i) (m i)).keep]) := by
  have inside : Test C (fun i => InScope (s i) (m i)) :=
    ((Num.lit C 0).lt root).and ((((Num.lit C 2).mul root).le len).and (len.le extent))
  have retained := (pos.add root).cons (len.sub root)
  have fresh := (pos.add ((len.div (Num.lit C 4)).add (Num.lit C 1))).cons (Num.lit C 0)
  refine Can.congr (selectTuple inside retained fresh) ?_
  intro i _
  dsimp only [move]
  split <;> rfl

def move_num {s : I → Scope} {m : I → Nat}
    (root : Num C (fun i => (s i).root)) (extent : Num C (fun i => (s i).extent))
    (len : Num C m) :
    Num C (fun i => (move (s i) (m i)).step) × Num C (fun i => (move (s i) (m i)).keep) := by
  have pair := move_next (s := s) root extent len (Num.lit C 0)
  exact ⟨Num.congr (pair.get 0) (fun i _ => Nat.zero_add _), pair.get 1⟩

namespace Root

theorem test_ready {a : Tape} {x : Root} (ok : pre a x) (go : active x) :
    ValidFrame a x.q (cmpStart x.start (x.start+x.d) (3*x.d) x.m) := by
  have r := ok.2
  rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr go.1)] at r
  exact ⟨ok.1, r.test go.2⟩

def body : Impl args pre (fun a x => tag args (step a x)) fee := by
  intro k
  let C := context args pre fee k
  have b : Num C (fun i => i.2.start) := Num.reg C 0 (fun _ => rfl)
  have n : Num C (fun i => i.2.len) := Num.reg C 1 (fun _ => rfl)
  have d : Num C (fun i => i.2.d) := Num.reg C 4 (fun _ => rfl)
  have m : Num C (fun i => i.2.m) := Num.reg C 5 (fun _ => rfl)
  have f : Num C (fun i => i.2.fuel) := Num.reg C 6 (fun _ => rfl)
  have zero := Num.lit C 0
  have guard : Test C (fun i => active i.2) :=
    (f.eq zero).not.and (((Num.lit C 4).mul d).le n)
  apply Can.branch guard
  · let D := C.on (fun i => active i.2)
    have width := (Num.lit C 3).mul d
    have l : Num D (fun i => (cmp i.1 i.2).value) := by
      refine common_num (C := D) (fun i => i.2.q) (b.on _) ((b.add d).on _) (width.on _) (m.on _)
        (fun _ h => test_ready h.1.1 h.2) ?_
      intro i h
      change (cmp i.1 i.2).work ≤ fee i.1 i.2
      simp only [fee, h.2, ↓reduceIte, Nat.le_refl]
    refine Can.save l 1 (fun _ => rfl) ?_
    intro E len _
    have r : Num E (fun i => i.2.s.root) := Num.reg E 3 (fun _ => rfl)
    have e : Num E (fun i => i.2.s.extent) := Num.reg E 4 (fun _ => rfl)
    have pos : Num E (fun i => i.2.d) := Num.reg E 5 (fun _ => rfl)
    have fuel : Num E (fun i => i.2.fuel) := Num.reg E 7 (fun _ => rfl)
    have pair := move_next (s := fun i => i.2.s) r e len pos
    have initial := ((Can.input E).drop 1).take 4
    have one := Num.lit E 1
    have next := one.cons (initial.append (pair.append (fuel.sub one)))
    have done := (Num.lit E 0).cons pos
    refine Can.congr (selectTuple (Num.eq len ((Num.lit E 3).mul pos)) done next) ?_
    intro i h
    simp only [step, h.2, ↓reduceIte]
    split <;> rfl
  · refine Can.congr ((zero.cons zero).on _) ?_
    intro i h
    simp only [step, h.2, ↓reduceIte]
    rfl

def impl : Impl args pre out pot := Impl.loop bounded law body

end Root

def roots_num (q : I → Query) {b n : I → Nat} {s : I → Scope}
    (hb : Num C b) (hn : Num C n)
    (root : Num C (fun i => (s i).root)) (extent : Num C (fun i => (s i).extent))
    (valid : ∀ i, C.ok i → ValidFrame (C.a i) (q i) (rootStart (b i) (n i) (s i)))
    (paid : ∀ i, C.ok i → (roots (C.a i).w (b i) (n i) (s i)).work ≤ C.budget i) :
    Num C (fun i => (roots (C.a i).w (b i) (n i) (s i)).value) := by
  have zero := Num.lit C 0
  have one := Num.lit C 1
  have d := (extent.sub root).add one
  exact Root.impl.call (fun i => ⟨q i,b i,n i,s i,(s i).extent-(s i).root+1,0,0,n i+1⟩)
    (hb.cons (hn.cons (root.cons (extent.cons (d.cons (zero.cons (hn.add one)))))))
    valid (Pay.of_le paid)

end Leftmost.RAM.GSImpl

import RAMGSSearch

/-!
# A word program for pattern preprocessing

The first root determines whether an extension is needed. A second
search runs only for a nonempty scope with a sufficiently large root.
In particular, an absent first root never incurs a second search.
-/

namespace Leftmost.RAM.GSImpl.Prep

open GS Window PrimitiveOps

variable {a : Tape} {x : Prep} {I : Type} {C : Ctx I}

theorem live (ok : pre a x) (nz : x.fuel ≠ 0) :
    Reach a.w x.q.p x.q.h x.q.lo x.q.hi (.prep x.u x.k x.paid (x.fuel-1+1)) := by
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr nz)]
  exact ok.2

theorem first_le (a : Tape) (x : Prep) (nz : x.fuel ≠ 0) :
    (first a x).work ≤ fee a x := by
  simp only [fee, nz, ↓reduceIte]
  split
  · exact Nat.le_refl _
  split
  · exact Nat.le_refl _
  · exact Nat.le_add_right _ _

def first_tuple (x : I → Prep)
    (b : Num C (fun i => (x i).q.p+(x i).u))
    (n : Num C (fun i => (x i).q.h-(x i).u))
    (valid : ∀ i, C.ok i → pre (C.a i) (x i) ∧ (x i).fuel ≠ 0)
    (paid : ∀ i, C.ok i → (first (C.a i) (x i)).work ≤ C.budget i) :
    Can C (fun i => [(first (C.a i) (x i)).value.root, (first (C.a i) (x i)).value.extent]) := by
  have zero := Num.lit C 0
  have r := roots_num (fun i => (x i).q) (s := fun _ => ⟨0,0⟩) b n zero zero
    (fun i h => ⟨(valid i h).1.1, (live (valid i h).1 (valid i h).2).first⟩)
    (by
      intro i h
      apply Nat.le_trans _ (paid i h)
      simp only [first, front]
      split
      · exact Nat.le_refl _
      · exact Nat.le_add_right _ _)
  refine Num.save r ?_
  intro B root old
  have zero' := Num.lit B 0
  apply Can.branch (root.eq zero')
  · refine Can.congr ((zero'.cons zero').on _) ?_
    intro i h
    simp only [first, front, h.2, ↓reduceIte]
  · let D := B.on (fun i => ¬(roots (C.a i).w ((x i).q.p+(x i).u)
      ((x i).q.h-(x i).u) ⟨0,0⟩).value = 0)
    have l := common_num (C := D) (fun i => (x i).q)
      ((old b).on _) (((old b).add root).on _) (((old n).sub root).on _)
      (((Num.lit B 3).mul root).on _)
      (by
        intro i h
        obtain ⟨ok,nz⟩ := valid i h.1
        exact ⟨ok.1, (live ok nz).extend rfl h.2⟩)
      (by
        intro i h
        apply Nat.le_trans _ (paid i h.1)
        simp only [first, front, h.2, ↓reduceIte]
        exact Nat.le_add_left _ _)
    refine Can.congr ((root.on _).cons ((root.on _).add l)) ?_
    intro i h
    simp only [first, front, h.2, ↓reduceIte]
    rfl

def quick (a : Tape) (x : Prep) :=
  (first a x).value.root = 0 ∨ (first a x).value.root < x.k

instance (a : Tape) (x : Prep) : Decidable (quick a x) := by unfold quick; infer_instance

theorem second_ready (ok : pre a x) (nz : x.fuel ≠ 0) (long : ¬quick a x) :
    ValidFrame a x.q (rootStart (x.q.p+x.u) (x.q.h-x.u) (first a x).value) := by
  obtain ⟨pos, large⟩ := not_or.mp long
  exact ⟨ok.1, (live ok nz).second rfl pos (Nat.le_of_not_lt large)⟩

theorem second_le (a : Tape) (x : Prep) (nz : x.fuel ≠ 0) (long : ¬quick a x) :
    (second a x).work ≤ fee a x := by
  obtain ⟨pos, large⟩ := not_or.mp long
  simp only [fee, nz, pos, large, ↓reduceIte]
  exact Nat.le_add_left _ _

def body : Impl args pre (fun a x => tag args (step a x)) fee := by
  intro k
  let C := context args pre fee k
  have p : Num C (fun i => i.2.q.p) := Num.reg C 0 (fun _ => rfl)
  have len : Num C (fun i => i.2.q.h) := Num.reg C 1 (fun _ => rfl)
  have u : Num C (fun i => i.2.u) := Num.reg C 2 (fun _ => rfl)
  have f : Num C (fun i => i.2.fuel) := Num.reg C 4 (fun _ => rfl)
  have zero := Num.lit C 0
  apply Can.branch (f.eq zero)
  · refine Can.congr ((zero.cons (u.cons (zero.cons zero))).on _) ?_
    intro i h
    simp only [step, h.2, ↓reduceIte]
    rfl
  let D := C.on (fun i => ¬ i.2.fuel = 0)
  have b : Num D (fun i => i.2.q.p+i.2.u) := (p.add u).on _
  have n : Num D (fun i => i.2.q.h-i.2.u) := (len.sub u).on _
  have scope := first_tuple (C := D) (fun i => i.2) b n
    (fun _ h => ⟨h.1.1,h.2⟩) (fun i h => first_le i.1 i.2 h.2)
  refine Can.save scope 2 (fun _ => rfl) ?_
  intro B saved old
  have r : Num B (fun i => (first i.1 i.2).value.root) := Num.reg B 0 (fun _ => rfl)
  have e : Num B (fun i => (first i.1 i.2).value.extent) := Num.reg B 1 (fun _ => rfl)
  have offset : Num B (fun i => i.2.u) := Num.reg B 4 (fun _ => rfl)
  have limit : Num B (fun i => i.2.k) := Num.reg B 5 (fun _ => rfl)
  have fuel : Num B (fun i => i.2.fuel) := Num.reg B 6 (fun _ => rfl)
  have done := (Num.lit B 0).cons (offset.cons saved)
  apply Can.branch (r.eq (Num.lit B 0))
  · refine Can.congr (done.on _) ?_
    intro i h
    have nz : i.2.fuel ≠ 0 := h.1.2
    simp only [step, nz, h.2, ↓reduceIte]
    rfl
  let present := fun i : Tape × Prep => ¬(first i.1 i.2).value.root = 0
  let large := fun i : Tape × Prep => ¬(first i.1 i.2).value.root < i.2.k
  have j := e.sub ((Num.lit B 3).mul r)
  have newU : Num B (fun i => i.2.u+strip (first i.1 i.2).value) :=
    offset.add (j.sub (j.mod r))
  have one := Num.lit B 1
  have head := one.cons ((((Can.input B).drop 2).take 2).append newU)
  have rest := fuel.sub one
  apply Can.branch ((r.lt limit).on present)
  · refine Can.congr (((head.append (limit.cons rest)).on present).on _) ?_
    intro i h
    have nz : i.2.fuel ≠ 0 := h.1.1.2
    have pos := h.1.2
    unfold present at pos
    simp only [step, nz, pos, h.2, ↓reduceIte]
    rfl
  · let E := (B.on present).on large
    have ready (i) (h : E.ok i) : ¬quick i.1 i.2 := fun q => q.elim h.1.2 h.2
    have z : Num E (fun i => (second i.1 i.2).value) :=
      roots_num (C := E) (fun i => i.2.q) (s := fun i => (first i.1 i.2).value)
        (((old b).on present).on large) (((old n).on present).on large)
        ((r.on present).on large) ((e.on present).on large)
        (fun i h => second_ready h.1.1.1.1 h.1.1.2 (ready i h))
        (fun i h => second_le i.1 i.2 h.1.1.2 (ready i h))
    refine Can.save z 1 (fun _ => rfl) ?_
    intro G answer prior
    have next := (prior ((head.on present).on large)).append
      (Can.append answer (prior ((rest.on present).on large)))
    have stop := prior ((done.on present).on large)
    refine Can.congr (selectTuple (Num.eq answer (Num.lit G 0)) stop next) ?_
    intro i h
    have nz : i.2.fuel ≠ 0 := h.1.1.2
    obtain ⟨pos, big⟩ := not_or.mp (ready i h)
    simp only [step, nz, pos, big, ↓reduceIte]
    split <;> rfl

def impl : Impl args pre out pot := Impl.loop bounded law body

end Leftmost.RAM.GSImpl.Prep

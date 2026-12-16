import RAMCandidateInterface
import RAMQuerySummary
import RAMQuerySave

/-!
# Two offsets per grid anchor

A single match contributes its distance. Multiple matches trigger two
left extensions and two right extensions. The right difference comes
first, and equal differences are emitted just once.
-/

namespace Leftmost.RAM.Candidate

open PrimitiveOps Window

variable {I : Type} {C : Ctx I} {l r s h lo hi x g : I → Nat}

def leftNum (left : LeftEndImpl) (low : Num C l) (pos : Num C x) (gap : Num C g)
    (ok : ∀ i, C.ok i → l i ≤ (C.a i).n ∧ x i + g i ≤ (C.a i).n)
    (pay : Pay C (fun i => x i - l i)) :
    Num C (fun i => leftEnd (C.a i).w (l i) (x i) (g i)) :=
  Impl.call left (fun i => (l i, x i, g i)) (low.cons (pos.cons gap)) ok pay

def rightNum (right : RightEndImpl) (high : Num C r) (pos : Num C x) (gap : Num C g)
    (ok : ∀ i, C.ok i → g i ≤ x i ∧ x i ≤ r i ∧ r i ≤ (C.a i).n)
    (pay : Pay C (fun i => r i - x i)) :
    Num C (fun i => rightEnd (C.a i).w (r i) (x i) (g i)) :=
  Impl.call right (fun i => (r i, x i, g i)) (high.cons (pos.cons gap)) ok pay

private theorem many_bounds {w : Nat → Nat} {s r h lo hi x y z : Nat}
    (hw : hi ≤ lo + h)
    (val : Valid w s h (s + lo) (min (s + hi) (r + 1 - h)) (.many x y z)) :
    s ≤ x ∧ x ≤ z ∧ z + h ≤ r ∧ y - x ≤ h := by
  have hg := (short_window val (by omega)).2.1
  have hx := val.first.1
  have hz := val.last.2.1
  have hxz := val.greatest _ val.first
  omega

private def distinct_offsets (right : Num C r) (left : Num C l) :
    Can C (fun i => if r i = l i then [r i] else [r i, l i]) := by
  -- Compute both differences once before testing for duplicates.
  have pair := right.cons left
  let D := C.replace pair
  apply pair.follow
  have R : Num D r := Num.reg D 0 (fun _ => rfl)
  have L : Num D l := Num.reg D 1 (fun _ => rfl)
  exact Can.ite (R.eq L) (R.on _) ((R.cons L).on _)

private def consume (left : LeftEndImpl) (right : RightEndImpl)
    (low : Num C l) (high : Num C r) (start : Num C s) (width : Num C h)
    (ok : ∀ i, C.ok i → l i ≤ s i ∧ s i + h i ≤ r i ∧ r i ≤ (C.a i).n ∧
      lo i ≤ 8 * (C.a i).n ∧ hi i ≤ lo i + h i)
    (pay : Pay C (fun i => r i - l i + h i))
    (data : Can C (fun i => summary (summarize (C.a i).w (s i) (h i) (s i + lo i)
      (min (s i + hi i) (r i + 1 - h i))))) :
    Can C (fun i => offsets (C.a i).w (l i) (r i) (s i) (h i) (lo i) (hi i)) := by
  let m i := summarize (C.a i).w (s i) (h i) (s i + lo i)
    (min (s i + hi i) (r i + 1 - h i))
  change Can C (fun i => summary (m i)) at data
  let many i := (summary (m i)).headD 0 = 2
  let x i := ((summary (m i)).drop 1).headD 0
  let y i := ((summary (m i)).drop 2).headD 0
  let z i := ((summary (m i)).drop 3).headD 0
  have test : Test C many := (data.get 0).eq (Num.lit C 2)
  apply Can.branch test
  · let D := C.on many
    have hit (i) (hi' : D.ok i) : m i = .many (x i) (y i) (z i) := by
      have yes : many i := hi'.2
      unfold many at yes
      unfold x y z
      cases eq : m i <;> simp [eq, summary] at yes ⊢
    have bounds (i) (hi' : D.ok i) :
        l i ≤ s i ∧ s i + h i ≤ r i ∧ r i ≤ ((C.on many).a i).n ∧
        s i ≤ x i ∧ x i ≤ z i ∧ z i + h i ≤ r i ∧ y i - x i ≤ h i := by
      obtain ⟨a, b, c, _, e⟩ := ok i hi'.1
      have val : Valid (C.a i).w (s i) (h i) (s i + lo i)
          (min (s i + hi i) (r i + 1 - h i)) (m i) := summarize_spec ..
      rw [hit i hi'] at val
      exact ⟨a, b, c, many_bounds e val⟩
    have X : Num D x := (data.get 1).on many
    have Y : Num D y := (data.get 2).on many
    have Z : Num D z := (data.get 3).on many
    have fee := pay.on many
    have gap := Y.sub X
    have zR := rightNum right (high.on many) (Z.add (width.on many)) gap
      (by intro i hi'; have := bounds i hi'; omega)
      (fee.down (by intro i hi'; have := bounds i hi'; omega))
    have sR := rightNum right (high.on many) ((start.add width).on many) gap
      (by intro i hi'; have := bounds i hi'; omega)
      (fee.down (by intro i hi'; have := bounds i hi'; omega))
    have xL := leftNum left (low.on many) X gap
      (by intro i hi'; have := bounds i hi'; omega)
      (fee.down (by intro i hi'; have := bounds i hi'; omega))
    have sL := leftNum left (low.on many) (start.on many) gap
      (by intro i hi'; have := bounds i hi'; omega)
      (fee.down (by intro i hi'; have := bounds i hi'; omega))
    have R := zR.sub sR
    have L := xL.sub sL
    apply Can.congr (distinct_offsets R L)
    intro i hi'
    unfold offsets
    rw [show summarize (C.a i).w (s i) (h i) (s i + lo i)
      (min (s i + hi i) (r i + 1 - h i)) = _ from hit i hi']
    rfl
  · have single := (data.get 0).eq (Num.lit C 1)
    have ans := Can.ite single (((data.get 1).sub start).on _) (Can.nil _)
    apply Can.congr (ans.on _)
    intro i hi'
    have no : ¬many i := hi'.2
    unfold many at no
    unfold offsets
    unfold m at no ⊢
    cases eq : summarize (C.a i).w (s i) (h i) (s i + lo i)
      (min (s i + hi i) (r i + 1 - h i)) <;> simp [eq, summary] at no ⊢

def offset_words (gs : ProbeImpl) (left : LeftEndImpl) (right : RightEndImpl)
    (low : Num C l) (high : Num C r) (start : Num C s) (width : Num C h)
    (lower : Num C lo) (upper : Num C hi)
    (ok : ∀ i, C.ok i → l i ≤ s i ∧ s i + h i ≤ r i ∧ r i ≤ (C.a i).n ∧
      lo i ≤ 8 * (C.a i).n ∧ hi i ≤ lo i + h i)
    (pay : Pay C (fun i => r i - l i + h i))
    (short : Pay C (fun i => 3 * h i + 1) :=
      (((pay.add pay).add pay).add (Pay.lit C 1)).down (by intro i _; omega)) :
    Can C (fun i => offsets (C.a i).w (l i) (r i) (s i) (h i) (lo i) (hi i)) := by
  let m i := summarize (C.a i).w (s i) (h i) (s i + lo i)
    (min (s i + hi i) (r i + 1 - h i))
  have data : Can C (fun i => summary (m i)) := by
    have table := Query.match_words gs start width (start.add lower)
      ((start.add upper).min ((high.add (Num.lit C 1)).sub width))
      (fun i hi' => TimedScan.anchor_query_fits _ (C.a i).pos (ok i hi').2.1
        (ok i hi').2.2.1 (ok i hi').2.2.2.1)
      (short.down (by
        intro i hi'
        have := (ok i hi').2.2.2.2
        have := probe_work (C.a i).w (s i) (h i) (s i + lo i)
          (min (s i + hi i) (r i + 1 - h i))
        omega))
    exact table.congr (fun _ _ => congrArg summary
      ((probe_spec ..).unique (summarize_spec ..)))
  -- Only the three indices and the tag are live after the matcher.
  -- Its private scratch space stays out of the saved argument.
  have len (i) : (summary (m i)).length = 4 := by cases m i <;> rfl
  let result : Shape C (fun i => summary (m i)) :=
    ⟨4, data.result.width, fun i hi => ⟨Nat.le_of_eq (len i), (data.result.check i hi).2⟩⟩
  let compact := { data with result := result }
  have window := (low.cons high).append (start.cons width)
  have saved := window.append compact
  let D := C.replace saved
  apply saved.follow
  exact consume (C := D) (l := l) (r := r) (s := s) (h := h) (lo := lo) (hi := hi)
    left right (Num.reg D 0 (fun _ => rfl)) (Num.reg D 1 (fun _ => rfl))
    (Num.reg D 2 (fun _ => rfl)) (Num.reg D 3 (fun _ => rfl))
    ok pay ((Can.input D).drop 4)

end Leftmost.RAM.Candidate

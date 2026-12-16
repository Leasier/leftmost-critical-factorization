import RAMQuerySeek
import RAMQuerySummary

/-!
# Intersecting the two matching summaries

The two calls to the exact matcher precede the loop. Twelve words
suffice for its fixed parameters, including the search limits and both
four-word summaries. Each iteration tests membership at reflected and
translated indices. The direction is fixed at program construction.
-/

namespace Leftmost.RAM.Query

open PrimitiveOps Window

variable {I : Type} {C : Ctx I}
variable {n e b L H d : I → Nat} {a z : I → Summary}

private def words (e b L H : Nat) (a z : Summary) : List Nat :=
  e :: b :: L :: H :: (summary a ++ summary z)

private def hit (e b L : Nat) (a z : Summary) (d : Nat) :=
  contains a (e - d) && contains z (b + (d - L))

private def test (data : Can C (fun i => words (e i) (b i) (L i) (H i) (a i) (z i)))
    (pos : Num C d) :
    Test C (fun i => hit (e i) (b i) (L i) (a i) (z i) (d i) = true) := by
  have left : Can C (fun i => summary (a i)) := by
    apply Can.congr ((data.drop 4).take 4)
    intro i _
    cases a i <;> rfl
  have right : Can C (fun i => summary (z i)) := by
    apply Can.congr (data.drop 8)
    intro i _
    cases a i <;> rfl
  have u := membership left ((data.get 0).sub pos)
  have v := membership right ((data.get 1).add (pos.sub (data.get 2)))
  apply Test.congr (u.and v)
  intro i _
  exact (Bool.and_eq_true _ _).symm.to_iff

private def answer (reverse : Bool) (f : Nat → Bool) (n L H : Nat) :=
  if reverse then largest f L H else first f L H n

private def fixed (reverse : Bool)
    (data : Can C (fun i => words (e i) (b i) (L i) (H i) (a i) (z i)))
    (size : Num C n) (low : Num C L) (high : Num C H)
    (range : ∀ i, C.ok i → L i ≤ H i ∧ H i ≤ (C.a i).n)
    (pay : Pay C (fun i => H i + 1 - L i)) :
    Num C (fun i => answer reverse (hit (e i) (b i) (L i) (a i) (z i))
      (n i) (L i) (H i)) := by
  have fuel := (high.add (Num.lit C 1)).sub low
  cases reverse with
  | false =>
    have scan := Can.scan data
      (fun _ i j => hit (e i) (b i) (L i) (a i) (z i) j = true)
      (by
        intro J D x j kept pos
        exact test (e := fun y => e (x y)) (b := fun y => b (x y))
          (L := fun y => L (x y)) (H := fun y => H (x y))
          (a := fun y => a (x y)) (z := fun y => z (x y)) kept pos)
      low fuel (fun i hi => by have := range i hi; omega) pay
    refine Num.save scan ?_
    intro D found old
    have ans := Num.ite (found.le (old high)) (found.on _)
      ((old (size.add (Num.lit C 1))).on _)
    exact ans
  | true =>
    have scan := Can.scan data
      (fun _ i j => hit (e i) (b i) (L i) (a i) (z i) (H i - j) = true)
      (by
        intro J D x j kept pos
        exact test (e := fun y => e (x y)) (b := fun y => b (x y))
          (L := fun y => L (x y)) (H := fun y => H (x y))
          (a := fun y => a (x y)) (z := fun y => z (x y)) kept ((kept.get 3).sub pos))
      (Num.lit C 0) fuel (fun i hi => by have := range i hi; omega) pay
    refine Num.save scan ?_
    intro D found old
    have ans := Num.ite (found.lt (old fuel)) (((old high).sub found).on _)
      ((Num.lit D 0).on _)
    exact ans

private def pieces (reverse : Bool) (gs : ProbeImpl)
    (size : Num C n) (endPos : Num C e) (start : Num C b) (low : Num C L) (high : Num C H)
    (valid : ∀ i, C.ok i → H i ≤ (C.a i).n ∧
      TimedScan.PiecesFit (C.a i).w (C.a i).n (e i) (b i) (L i) (H i))
    (pay : Pay C (fun i => (twoStream (C.a i).w (e i) (b i) (L i) (H i)).work +
      (H i + 1 - L i))) :
    Num C (fun i => answer reverse (twoStream (C.a i).w (e i) (b i) (L i) (H i)).value
      (n i) (L i) (H i)) := by
  let active := fun i => L i ≤ H i
  apply Num.branch (low.le high)
  · let D := C.on active
    have budget := pay.on active
    have left := match_words gs (start.on active) (low.on active)
      ((endPos.sub high).on active) (((endPos.sub low).add (Num.lit C 1)).on active)
      (fun i hi => ((valid i hi.1).2.2.1 hi.2).1)
      (budget.down (by
        intro i hi
        have h : L i ≤ H i := hi.2
        simp only [twoStream, h, ↓reduceIte, Ctx.on]
        omega))
    have right := match_words gs ((endPos.sub low).on active) (low.on active)
      (start.on active) (((start.add (high.sub low)).add (Num.lit C 1)).on active)
      (fun i hi => ((valid i hi.1).2.2.1 hi.2).2)
      (budget.down (by
        intro i hi
        have h : L i ≤ H i := hi.2
        simp only [twoStream, h, ↓reduceIte, Ctx.on]
        omega))
    let a := fun i => (probe (C.a i).w (b i) (L i) (e i - H i) (e i - L i + 1)).value
    let z := fun i => (probe (C.a i).w (e i - L i) (L i) (b i) (b i + (H i - L i) + 1)).value
    have kept : Can D (fun i => words (e i) (b i) (L i) (H i) (a i) (z i)) :=
      ((endPos.cons (start.cons (low.cons high))).on active).append (left.append right)
    have scan := fixed reverse kept (size.on active) (low.on active) (high.on active)
      (fun i hi => ⟨hi.2, (valid i hi.1).1⟩)
      (budget.down (fun _ _ => Nat.le_add_left _ _))
    apply Num.congr scan
    intro i hi
    have h : L i ≤ H i := hi.2
    rw [twoStream, ite_eq_left h]
    rfl
  · cases reverse
    · refine Num.congr ((size.add (Num.lit C 1)).on _) ?_
      intro i hi
      have h : ¬ L i ≤ H i := hi.2
      simp [answer, first, twoStream, h, show H i + 1 - L i = 0 by omega, seek]
    · refine Num.congr (Num.lit _ 0) ?_
      intro i hi
      have h : ¬ L i ≤ H i := hi.2
      simp [answer, largest, twoStream, h, show H i + 1 - L i = 0 by omega, seek]

def border_num (gs : ProbeImpl) (size : Num C n) (low : Num C L) (high : Num C H)
    (valid : ∀ i, C.ok i → n i = (C.a i).n ∧ L i ≤ n i ∧ H i ≤ n i ∧ H i < 2 * L i)
    (pay : Pay C (fun i => (borderStep (C.a i).w (n i) (L i) (H i)).work)) :
    Num C (fun i => (borderStep (C.a i).w (n i) (L i) (H i)).value) := by
  refine pieces true gs size size (Num.lit C 0) low high ?_ pay
  intro i hi
  obtain ⟨eq, hl, hh, h2⟩ := valid i hi
  exact ⟨by omega, TimedScan.pieces_fit _ (C.a i).pos (by omega) hh
    (by omega) (by omega) h2⟩

def internal_num (gs : ProbeImpl) (size : Num C n) (cut : Num C e)
    (low : Num C L) (high : Num C H)
    (valid : ∀ i, C.ok i → n i = (C.a i).n ∧ e i ≤ n i ∧ L i ≤ n i ∧ H i < 2 * L i)
    (pay : Pay C (fun i => (internalQuery (C.a i).w (n i) (e i) (L i) (H i)).work)) :
    Num C (fun i => (internalQuery (C.a i).w (n i) (e i) (L i) (H i)).value) := by
  refine pieces false gs size cut cut low (high.min (cut.min (size.sub cut))) ?_ pay
  intro i hi
  obtain ⟨eq, hc, hl, h2⟩ := valid i hi
  exact ⟨by omega, TimedScan.pieces_fit _ (C.a i).pos
    (by omega) (by omega) (by omega) (by omega) (by omega)⟩

end Leftmost.RAM.Query

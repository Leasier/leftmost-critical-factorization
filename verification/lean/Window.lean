import Geometry
import Occurrences

/-!
# Matching summaries and maximal periodic intervals

Both the candidate enumeration in Section 5 and BlockMax in Appendix B
need only the first, second and last starts from a matching stream.
`summarize` gives executable reference semantics using bounded searches.
`Valid.unique` allows any exact stream providing this summary to replace
those searches. All bounds on starts and intervals are half-open.
-/

namespace Leftmost.Window

universe u
variable {α : Type u} {w : Nat → α} {p h lo hi x y z a b g : Nat}

inductive Summary where
  | empty
  | single (x : Nat)
  | many (x y z : Nat)
  deriving Repr, DecidableEq

def Valid (w : Nat → α) (p h lo hi : Nat) : Summary → Prop
  | .empty => ∀ t, ¬Hit w p h lo hi t
  | .single x => Hit w p h lo hi x ∧ ∀ t, Hit w p h lo hi t → t = x
  | .many x y z => Span w p h lo hi x y z

private theorem Span.not_single (s : Span w p h lo hi x y z)
    {t} (hs : Valid w p h lo hi (.single t)) : False := by
  have a := hs.2 _ s.first
  have b := hs.2 _ s.second
  have c := s.lt
  omega

theorem Valid.unique {u v : Summary} (hu : Valid w p h lo hi u) (hv : Valid w p h lo hi v) :
    u = v := by
  cases u <;> cases v
  · rfl
  · exact False.elim (hu _ hv.1)
  · exact False.elim (hu _ hv.first)
  · exact False.elim (hv _ hu.1)
  · exact congrArg Summary.single (hv.2 _ hu.1)
  · exact False.elim (Span.not_single hv hu)
  · exact False.elim (hv _ hu.first)
  · exact False.elim (Span.not_single hu hv)
  · rename_i a b c i j k
    have e : a = i := Nat.le_antisymm (hu.least _ hv.first) (hv.least _ hu.first)
    subst i
    have f : b = j := Nat.le_antisymm (hu.next _ hv.second hv.lt) (hv.next _ hu.second hu.lt)
    have g : c = k := Nat.le_antisymm (hv.greatest _ hu.last) (hu.greatest _ hv.last)
    rw [f, g]

section Search

variable [DecidableEq α]

def firstHit (w : Nat → α) (p h lo hi : Nat) : Nat :=
  seek (fun i => Same w p i h) lo (hi - lo)

theorem firstHit_spec (w : Nat → α) (p h lo hi : Nat) :
    (firstHit w p h lo hi < hi → Hit w p h lo hi (firstHit w p h lo hi)) ∧
    ∀ i, Hit w p h lo hi i → firstHit w p h lo hi ≤ i := by
  unfold firstHit
  have f := seek_spec (fun i => Same w p i h) lo (hi - lo)
  exact ⟨fun hlt => ⟨f.1, hlt, f.2.2.1 (by omega)⟩,
    fun _ hi => seek_le _ _ hi.1 hi.2.2⟩

def lastHit (w : Nat → α) (p h lo hi : Nat) : Nat :=
  hi - 1 - seek (fun i => Same w p (hi - 1 - i) h) 0 (hi - lo)

theorem lastHit_spec (hit : Hit w p h lo hi x) :
    Hit w p h lo hi (lastHit w p h lo hi) ∧
    ∀ i, Hit w p h lo hi i → i ≤ lastHit w p h lo hi := by
  have first := hit.1
  have last := hit.2.1
  have rev (j : Nat) (hj : Hit w p h lo hi j) : Same w p (hi - 1 - (hi - 1 - j)) h := by
    have := hj.2.1
    rw [show hi - 1 - (hi - 1 - j) = j by omega]
    exact hj.2.2
  have f := seek_least (fun i => Same w p (hi - 1 - i) h) 0 (hi - lo)
    ⟨hi - 1 - x, by omega, by omega, rev x hit⟩
  unfold lastHit
  have bound := f.2 (hi - 1 - x) ⟨Nat.zero_le _, rev x hit⟩
  refine ⟨⟨by omega, by omega, f.1.2⟩, ?_⟩
  intro i hi'
  have := hi'.2.1
  have hle := f.2 (hi - 1 - i) ⟨Nat.zero_le _, rev i hi'⟩
  omega

def summarize (w : Nat → α) (p h lo hi : Nat) : Summary :=
  let x := firstHit w p h lo hi
  if x < hi then
    let y := firstHit w p h (x + 1) hi
    if y < hi then .many x y (lastHit w p h lo hi)
    else .single x
  else .empty

theorem summarize_spec (w : Nat → α) (p h lo hi : Nat) :
    Valid w p h lo hi (summarize w p h lo hi) := by
  have hx := firstHit_spec w p h lo hi
  let x := firstHit w p h lo hi
  have hy := firstHit_spec w p h (x + 1) hi
  change Valid _ _ _ _ _ (if x < hi then
    if firstHit w p h (x + 1) hi < hi then
      .many x (firstHit w p h (x + 1) hi) (lastHit w p h lo hi)
    else .single x
    else .empty)
  split
  · rename_i hlt
    have hit := hx.1 hlt
    have hlox : lo ≤ x := hit.1
    have later (i : Nat) (hi' : Hit w p h lo hi i) (hxi : x < i) :
        firstHit w p h (x + 1) hi ≤ i := hy.2 _ ⟨hxi, hi'.2⟩
    split
    · rename_i ht
      obtain ⟨yl, yr⟩ := hy.1 ht
      have z := lastHit_spec hit
      exact ⟨hit, ⟨by omega, yr⟩, z.1, yl, hx.2, later, z.2⟩
    · refine ⟨hit, ?_⟩
      intro i hi'
      have ihi := hi'.2.1
      have hle : x ≤ i := hx.2 _ hi'
      have := later i hi'
      omega
  · intro i hi'
    have ihi := hi'.2.1
    have hle : x ≤ i := hx.2 _ hi'
    omega

end Search

/-- A common period for the pattern and the entire union of its copies. -/
theorem Span.periods (s : Span w p h lo hi x y z) (hw : hi ≤ lo + h) :
    Run w p (p + h - (y - x)) (y - x) ∧
    Run w x (z + h - (y - x)) (y - x) := by
  have hxy := s.lt
  have hxl := s.first.1
  have hzr := s.last.2.1
  have per := overlap s.first.2.2 s.second.2.2 (Nat.le_of_lt hxy)
  constructor
  · intro i hlo hhi
    have e := per (i - p) (by omega)
    rwa [show p + (i - p) = i by omega,
         show p + (i - p + (y - x)) = i + (y - x) by omega] at e
  · intro i hlo hhi
    by_cases hi' : i < x + h
    · have e := (s.first.2.2 (i - x) (by omega)).symm.trans (s.second.2.2 _ (by omega))
      rwa [show x + (i - x) = i by omega,
           show y + (i - x) = i + (y - x) by omega] at e
    · have e := per (i - z) (by omega)
      rw [s.last.2.2 (i - z) (by omega), s.last.2.2 _ (by omega),
          show z + (i - z) = i by omega,
          show z + (i - z + (y - x)) = i + (y - x) by omega] at e
      exact e

section Extend

variable [DecidableEq α]

/-- Move the left boundary back until the first failed comparison. -/
def leftEnd (w : Nat → α) (lo a g : Nat) : Nat :=
  a - seek (fun t => w (a - 1 - t) ≠ w (a - 1 - t + g)) 0 (a - lo)

theorem leftEnd_spec (w : Nat → α) (g : Nat) (hlo : lo ≤ a) :
    lo ≤ leftEnd w lo a g ∧ leftEnd w lo a g ≤ a ∧
    Run w (leftEnd w lo a g) a g ∧
    (lo < leftEnd w lo a g → w (leftEnd w lo a g - 1) ≠ w (leftEnd w lo a g - 1 + g)) := by
  unfold leftEnd
  let t := seek (fun i => w (a - 1 - i) ≠ w (a - 1 - i + g)) 0 (a - lo)
  have f := seek_spec (fun i => w (a - 1 - i) ≠ w (a - 1 - i + g)) 0 (a - lo)
  have ht : t ≤ a - lo := by simpa using f.2.1
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro i il ir
    have e := f.2.2.2 (a - 1 - i) (Nat.zero_le _) (by omega)
    rw [show a - 1 - (a - 1 - i) = i by omega] at e
    exact Classical.byContradiction e
  · intro hl
    have e : w (a - 1 - t) ≠ w (a - 1 - t + g) := f.2.2.1 (by omega)
    rw [show a - 1 - t = a - t - 1 by omega] at e
    exact e

/-- The right boundary is the first failed right-hand position, or the cap. -/
def rightEnd (w : Nat → α) (hi b g : Nat) : Nat :=
  seek (fun t => w (t - g) ≠ w t) b (hi - b)

theorem rightEnd_spec (w : Nat → α) (hg : g ≤ b) (hhi : b ≤ hi) :
    b ≤ rightEnd w hi b g ∧ rightEnd w hi b g ≤ hi ∧
    Run w (b - g) (rightEnd w hi b g - g) g ∧
    (rightEnd w hi b g < hi → w (rightEnd w hi b g - g) ≠ w (rightEnd w hi b g)) := by
  unfold rightEnd
  have f := seek_spec (fun t => w (t - g) ≠ w t) b (hi - b)
  refine ⟨f.1, by omega, ?_, fun hlt => f.2.2.1 (by omega)⟩
  intro i il ir
  have e := f.2.2.2 (i + g) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at e
  exact Classical.byContradiction e

/-- The maximal period-`g` interval in `[lo,hi)` containing `[a,b)`. -/
structure Maximal (w : Nat → α) (lo hi a b g l r : Nat) : Prop where
  lower : lo ≤ l
  left : l ≤ a
  right : b ≤ r
  upper : r ≤ hi
  periodic : Run w l (r - g) g
  leftFail : lo < l → w (l - 1) ≠ w (l - 1 + g)
  rightFail : r < hi → w (r - g) ≠ w r

theorem extend_period (hlo : lo ≤ a) (hhi : b ≤ hi) (hg : a + g ≤ b)
    (h : Run w a (b - g) g) :
    Maximal w lo hi a b g (leftEnd w lo a g) (rightEnd w hi b g) := by
  obtain ⟨ll, la, lp, lf⟩ := leftEnd_spec w g hlo
  obtain ⟨br, rr, rp, rf⟩ := rightEnd_spec w (by omega : g ≤ b) hhi
  refine ⟨ll, la, br, rr, ?_, lf, rf⟩
  intro i il ir
  by_cases ha : i < a
  · exact lp i il ha
  by_cases hb : i < b - g
  · exact h i (by omega) hb
  exact rp i (by omega) ir

end Extend

end Leftmost.Window

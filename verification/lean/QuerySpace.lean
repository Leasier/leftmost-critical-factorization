import CallSpace
import GSBounds

/-!
# Matcher registers at the solver's calls

Every matching window in the period, local, repeated-prefix and candidate
procedures satisfies `QueryFits`. Apply the concrete matcher's register
bounds with these request parameters. The comparison loop reads only
positions of the original input, even for empty windows.
-/

namespace Leftmost.TimedScan

open PrimitiveOps

universe u
variable {α : Type u} [DecidableEq α] {w : Nat → α}
variable {n p h lo hi a b i cost fuel : Nat} {frame : GS.Frame}

/-- At most ten local numeric registers, each holding at most nine words
of `n.log2 + 1` bits. This includes the three summary indices. -/
theorem QueryFits.storage (ok : QueryFits w n p h lo hi) (hn : 0 < n)
    (run : GS.Reach w p h lo hi frame) :
    frame.registers.length ≤ 10 ∧ ∀ j ∈ frame.registers, Fits n 9 j := by
  obtain ⟨len, reg⟩ := run.storage
  refine ⟨len, ?_⟩
  intro j mem
  have upper := reg j mem
  have pat := ok.1.pattern
  have high := ok.1.high
  by_cases le : j ≤ lo
  · have small : Fits n 5 lo := ok.2.2.2.1
    unfold Fits at *
    exact Nat.lt_of_le_of_lt le (Nat.lt_of_lt_of_le small
      (Nat.pow_le_pow_right (by decide) (by omega)))
  exact scaled_fits (k := 8) (by omega)

theorem QueryFits.reads (ok : QueryFits w n p h lo hi)
    (run : GS.Reach w p h lo hi (.cmp a b i cost (fuel + 1))) :
    a + i < n ∧ b + i < n :=
  run.reads ok.1.pattern ok.1.text

/-- The largest temporary used by the normalization in `probe` also
fits, including the rounding adjustment. -/
theorem QueryFits.normalization (ok : QueryFits w n p h lo hi) (hn : 0 < n) :
    let out := GS.stream w p h lo hi pushHit .empty
    Fits n 9 (out.work + (hi - lo) + 1 + 25) := by
  have pat := ok.1.pattern
  have high := ok.1.high
  have ticks := (GS.stream_spec w p h lo hi pushHit .empty).2
  unfold matchWork at ticks
  dsimp only
  exact scaled_fits (k := 8) (by omega)

/-- A single uniform statement, usable at every call site. -/
def MatchingFits (w : Nat → α) (n : Nat) : Prop :=
  ∀ p h lo hi, QueryFits w n p h lo hi →
    (∀ frame, GS.Reach w p h lo hi frame →
      frame.registers.length ≤ 10 ∧ ∀ j ∈ frame.registers, Fits n 9 j) ∧
    (∀ a b i cost fuel, GS.Reach w p h lo hi (.cmp a b i cost (fuel + 1)) →
      a + i < n ∧ b + i < n) ∧
    Fits n 9 ((GS.stream w p h lo hi pushHit .empty).work + (hi - lo) + 1 + 25)

theorem matching_space (w : Nat → α) (hn : 0 < n) : MatchingFits w n :=
  fun _ _ _ _ ok =>
    ⟨fun _ => ok.storage hn, fun _ _ _ _ _ => ok.reads, ok.normalization hn⟩

end Leftmost.TimedScan

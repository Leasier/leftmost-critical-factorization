import ReadOnly
import ScanBuffers
import PrimitiveSpace
import QuerySpace

/-!
# Leftmost critical factorization over an unordered alphabet

The two inputs to `TimedScan.solve` are a read-only word and its length.
The specification uses only pointwise equality. `main_result` combines
the least period, least critical cut, normalized work and workspace bounds.

The space model describes the live data of the algorithm. Each unbounded
iteration reuses the same registers on the next tail call. Proof histories,
including occurrences and records from prior iterations, are erased.
-/

namespace Leftmost
open PrimitiveOps TimedScan
universe u
variable {α : Type u} [DecidableEq α] {n : Nat}

/-- Bounds on the values retained across calls, local scratch data, and
individual matching frames. `Fits n k x` measures `x` in `k` words of
`n.log2 + 1` bits. Each field follows the actual input or all admissible
queries of the corresponding routine. -/
structure Workspace (w : Nat → α) (n : Nat) : Prop where
  scan : SolveFits w n
  scratch : ScanBuffers w n
  primitives : PrimitiveFits w n
  matcher : MatchingFits w n

/-- The word-RAM result with an explicit, deliberately loose work bound.
There are no hypotheses on the execution, matching results, or trace. -/
theorem main_result (w : Nat → α) (hn : 0 < n) :
    let p := (period w n).value
    let out := solve w n
    Least (Period w n) p ∧ Least (Critical w n p) out.value ∧
      out.value < p ∧ out.work ≤ 7893000 * n ∧ Workspace w n := by
  have hp := period_spec w hn
  obtain ⟨hc, work, space⟩ := solve_correct w hn
  rw [← period_eq w hn] at hc
  obtain ⟨i, ip, crit⟩ := exists_early_critical hp
  exact ⟨hp, hc, Nat.lt_of_le_of_lt (hc.2 i crit) ip, work,
    space, scan_buffers w hn, primitive_space w hn, matching_space w hn⟩

/-- The array interface with its own computed period. No comparison
word, a priori period or out-of-range input convention is required. -/
theorem findCut_spec (a : Array α) (ha : 0 < a.size) :
    let w := arrayWord a ha
    let p := (period w a.size).value
    let out := solve w a.size
    findCut? a = some out.value ∧
      Least (Period w a.size) p ∧ Least (Critical w a.size p) out.value ∧
      out.value < p ∧ out.work ≤ 7893000 * a.size ∧ Workspace w a.size := by
  exact ⟨by simp only [findCut?, dite_eq_left ha], main_result (arrayWord a ha) ha⟩

end Leftmost

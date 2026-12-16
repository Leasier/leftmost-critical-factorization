import LoopWork
import Longest

/-!
# Combining preprocessing and the costed scan

Computing the global period, finding the longest repeated prefix, initializing
the state, and running the scan are all included. The trace is only a witness
in the proof. Execution starts from `w` and `n` alone.
-/

namespace Leftmost.TimedScan

open PrimitiveOps Amortized

universe u
variable {α : Type u} [DecidableEq α] {w : Nat → α}
variable {n p r : Nat} {weights next N : Nat → Nat}

/-- Initial state, charging one unit for the zero table and the cut.
For constant words no longest-prefix query is needed. -/
def startCall (w : Nat → α) (n p : Nat) : Timed State :=
  if p = 1 then ⟨⟨0, 0⟩, 1⟩
  else
    let rep := longest w n p
    ⟨⟨rep.value+1, 0⟩, rep.work+1⟩

theorem startCall_value (hp : Least (Period w n) p) :
    (startCall w n p).value = initial w n p := by
  have pos := hp.1.1
  unfold startCall initial
  split
  · rfl
  · dsimp only
    rw [longest_eq hp (by omega)]

theorem startCall_work (hp : Least (Period w n) p) :
    (startCall w n p).work ≤ 39*n+1 := by
  have pos := hp.1.1
  unfold startCall
  split
  · dsimp only
    omega
  · exact Nat.add_le_add_right (longest_work hp (by omega)) _

/-- Costed evaluation using the stream contracts of `PrimitiveOps`. Reserve
`gp.value` units for computing the grid height once, even if the only
available implementation of `log2` uses successive shifts. -/
def solve (w : Nat → α) (n : Nat) : Timed Nat :=
  let gp := period w n
  let start := startCall w n gp.value
  let result := loopCall w n gp.value n start.value (gp.work + start.work + gp.value)
  ⟨result.value.cut, result.work⟩

theorem solve_value (hp : Least (Period w n) p) (hr : r ≤ p)
    (follows : Follows w n p weights next r n (initial w n p)) :
    (solve w n).value = leftmostCut w n := by
  have hn := Nat.lt_of_lt_of_le hp.1.1 hp.1.2.1
  have eq := (period_spec w hn).unique hp
  have globalEq := (globalPeriod_spec w hn).unique hp
  simp only [solve, eq, startCall_value hp, loopCall_value hp (Nat.le_trans hr hp.1.2.1) follows,
    leftmostCut, globalEq, runPacked]

theorem solve_units (hp : Least (Period w n) p) (hr : r ≤ p)
    (follows : Follows w n p weights next r n (initial w n p)) :
    (solve w n).work ≤ 3000 * fullUnits weights next n p r := by
  have hn := Nat.lt_of_lt_of_le hp.1.1 hp.1.2.1
  have eq := (period_spec w hn).unique hp
  have gpCost := period_work w hn
  have initCost := startCall_work hp
  have runCost := loopCall_work hp (Nat.le_trans hr hp.1.2.1) follows
    ((period w n).work + (startCall w n p).work + p)
  have pn := hp.1.2.1
  simp only [solve, eq, startCall_value hp, fullUnits]
  omega

/-- A uniform linear bound including initialization and the final local query.
The numerical constant is a coarse upper bound in the abstract work model. -/
theorem solve_work (hp : Least (Period w n) p) (hr : r ≤ p)
    (follows : Follows w n p weights next r n (initial w n p))
    (tr : Trace weights N r) (mv : Moves next r) (bound : ∀ i, i < r → weights i ≤ p) :
    (solve w n).work ≤ 7893000 * n :=
  tr.linear_cost mv bound hr hp.1.2.1 hp.1.1 (solve_units hp hr follows)

end Leftmost.TimedScan

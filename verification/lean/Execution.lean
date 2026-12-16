import Trace
import Workspace

/-!
# Instantiating the costed solver

The physical loop and the proof-only history agree at every visited cut.
Neither a trace nor any promised answers to period queries are inputs.
The work unit includes the measured matching loops and the summary update
allowance, rounded up as in `Probe`.
-/

namespace Leftmost
universe u
variable {α : Type u} [DecidableEq α] {w : Nat → α}
variable {n p r i j fuel : Nat}

/-- Reindexing at a destination preserves the whole table. -/
theorem history_stable (ij : i ≤ j) (dest : j ≤ (history w n p i).cut) :
    history w n p j = history w n p i := by
  induction j with
  | zero => rw [show i = 0 by omega]
  | succ j ih =>
    by_cases eq : i = j+1
    · rw [eq]
    have prev := ih (by omega) (by omega)
    have skip : ¬ visited w n p j := by unfold visited; rw [prev]; omega
    rw [skip_history skip, prev]

theorem Problem.follows_from (pr : Problem w n p r) (ir : i ≤ r) (vi : visited w n p i)
    (gas : r < i + fuel) :
    TimedScan.Follows w n p (weightAt w n p) (successor w n p) r fuel (history w n p i) := by
  induction fuel generalizing i with
  | zero => omega
  | succ fuel ih =>
    have cut : (history w n p i).cut = i := vi
    by_cases eq : i = r
    · exact .stop (cut.trans eq) (by rw [cut, eq, pr.answer])
    have before : i < r := by omega
    have h := (pr.visit_step before vi).1
    have move := Nat.lt_of_le_of_lt h.start h.progress
    have valid := (pr.invariant (show i+1 ≤ r from before)).1.bound
    have stable := history_stable move (Nat.le_refl _)
    have vq : visited w n p (history w n p (i+1)).cut := congrArg State.cut stable
    have tail := ih valid vq (by omega)
    rw [stable] at tail
    apply TimedScan.Follows.move
    · omega
    · rw [cut]
      intro he
      have := pr.first.2 i ⟨by have := pr.first.1.1; omega, he ▸ h.least⟩
      omega
    · rw [cut, successor, ite_eq_left vi, step_history vi]
    · rw [cut, successor, ite_eq_left vi]
      exact move
    · simp only [cut, weightAt, vi, true_and]
      have := h.least.1.1
      split <;> omega
    · rw [cut, ← step_history vi]
      exact tail

/-- Including the cases of a constant word and an immediate terminal cut. -/
theorem Problem.follows (pr : Problem w n p r) :
    TimedScan.Follows w n p (weightAt w n p) (successor w n p) r n (initial w n p) := by
  obtain ⟨start, rp, pn⟩ := pr.range
  have init := initial_history (w := w) (n := n) (p := p) (Nat.le_refl _)
  have vi : visited w n p (initial w n p).cut := congrArg State.cut init
  have h := pr.follows_from (fuel := n) start vi (by omega)
  rwa [init] at h

namespace TimedScan

/-- Correct answer, linear stream work, and bounds on the live registers
of every iteration, for every nonempty word over any equality alphabet. -/
theorem solve_correct (w : Nat → α) (hn : 0 < n) :
    Least (Critical w n (globalPeriod w n)) (solve w n).value ∧
    (solve w n).work ≤ 7893000 * n ∧ SolveFits w n := by
  have pr : Problem w n (globalPeriod w n) (leftmostCut w n) :=
    ⟨globalPeriod_spec w hn, leftmostCut_correct w hn⟩
  have rp := Nat.le_of_lt pr.range.2.1
  have run := pr.follows
  exact ⟨by rw [solve_value pr.period rp run]; exact pr.first,
    solve_work pr.period rp run pr.trace pr.moves pr.weight_bound,
    solve_space pr run pr.trace pr.moves pr.weight_bound⟩

end TimedScan

end Leftmost

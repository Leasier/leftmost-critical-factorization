import RAMSolve
import RAMMachineBridge

/-!
# Uniform end-to-end machine bounds

The order of quantifiers is essential. A single finite program, a width
multiplier and resource constants serve every length and every alphabet.
The only input-dependent data at entry are the length and the read-only
symbol comparisons. `Machine.Halts` counts calls to the deterministic
transition function and bounds storage at every observation.
-/
namespace Leftmost
open PrimitiveOps TimedScan RAM

universe u

namespace RAM

/-- The executable witnesses underlying the two specifications. -/
def Solver.program : Program := (impl 2).program
def Solver.cutProgram : Program := (cut_impl 2).program

/-- Run a program over the concrete alphabet, without constructing the
logical renaming used in the proof. Absorb the additive unit for `n > 0`. -/
theorem Solver.machine {result : Tape → Nat → List Nat}
    (impl : Impl args pre result cost) {α : Type u} [DecidableEq α] (w : Nat → α)
    {n : Nat} (hn : 0 < n) :
    let p := (impl 2).program
    Machine.Halts (p.config (letterEq w) n) [n] (result (Tape.ofWord w n hn) n)
      (p.rate*2*n) p.space := by
  have obs := impl.machine 2 (Tape.ofWord w n hn) n rfl (Bound.one (Fits.size n))
    (letterEq w) (letterEq_agree w hn)
  have bound (c : Nat) : c*(n+1) ≤ c*2*n := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left c (by omega)
  exact obs.mono (bound _) (Nat.le_refl _)

theorem Solver.output {α : Type u} [DecidableEq α] (w : Nat → α) {n : Nat} (hn : 0 < n) :
    out (Tape.ofWord w n hn) n = [(period w n).value,(solve w n).value] := by
  have eq : SamePattern (Tape.ofWord w n hn).w w n :=
    fun _ _ hi hj => Tape.ofWord_eq w hn hi hj
  unfold out periodOf cutOf
  rw [period_eq _ hn,period_eq w hn,eq.globalPeriod,solve_same eq hn]

end RAM

/-- The concrete machine program returns the same pair as the two
source-level evaluators, including at length one. -/
theorem run_program {α : Type u} [DecidableEq α] (w : Nat → α) {n : Nat} (hn : 0 < n) :
    let p := Solver.program
    Machine.Halts (p.config (letterEq w) n) [n] [(period w n).value,(solve w n).value]
      (p.rate*2*n) p.space := by
  have h := Solver.machine Solver.impl w hn
  rw [Solver.output w hn] at h
  exact h

/-- A finite program returning the least global period and the first
critical cut. `c*n` counts machine instructions and `s` is a constant
number of `n.log2 + 1` bit words of auxiliary storage. -/
theorem machine_result :
    ∃ (program : Code) (k c s : Nat), ∀ (α : Type u) [DecidableEq α]
      (w : Nat → α) (n : Nat), 0 < n →
        let p := (period w n).value
        let r := (solve w n).value
        Machine.Halts ⟨letterEq w,n,k,program⟩ [n] [p,r] (c*n) s ∧
          Least (Period w n) p ∧ Least (Critical w n p) r ∧ r < p := by
  let p := Solver.program
  refine ⟨p.code,p.k,p.rate*2,p.space,?_⟩
  intro α _ w n hn
  obtain ⟨hp,hr,lt,_⟩ := main_result w hn
  exact ⟨run_program w hn,hp,hr,lt⟩

/-- The one-output variant agrees with the executable array interface. -/
theorem findCut_machine :
    ∃ (program : Code) (k c s : Nat), ∀ (α : Type u) [DecidableEq α]
      (a : Array α) (ha : 0 < a.size),
        ∃ r, findCut? a = some r ∧
          Machine.Halts ⟨letterEq (arrayWord a ha),a.size,k,program⟩
            [a.size] [r] (c*a.size) s := by
  let p := Solver.cutProgram
  refine ⟨p.code,p.k,p.rate*2,p.space,?_⟩
  intro α _ a ha
  let w := arrayWord a ha
  have eq : SamePattern (Tape.ofWord w a.size ha).w w a.size :=
    fun _ _ hi hj => Tape.ofWord_eq w ha hi hj
  have exec := Solver.machine Solver.cut_impl w ha
  simp only [Solver.cutOf,solve_same eq ha] at exec
  exact ⟨_,(findCut_spec a ha).1,exec⟩

end Leftmost

import RAMResult
import RAMVMRun
import RAMVMSafetyBits

/-!
# Leftmost critical factorization on a word RAM

One finite ROM works for all nonempty inputs over arbitrary alphabets.
Its environment uses the length and an equality test on read-only
positions. The time bound counts instructions,
including the final halt. The space bound includes all data cells and
the fixed control and temporary registers.
-/

namespace Leftmost
open PrimitiveOps TimedScan RAM

universe u

namespace RAM.Solver

def executable : VM.Executable := (impl 2).executable
def cutExecutable : VM.Executable := (cut_impl 2).executable

theorem compiled {result : Tape → Nat → List Nat}
    (h : Impl args pre result cost) {α : Type u} [DecidableEq α] (w : Nat → α)
    {n : Nat} (hn : 0 < n) {same : Nat → Nat → Bool}
    (agree : ∀ i j, i < n → j < n → (same i j = true ↔ w i = w j)) :
    let p := (h 2).executable
    VM.Halts (p.env same n) (VM.initial p.data [n])
      (result (Tape.ofWord w n hn) n) (p.linear*n) p.workspace := by
  let p := (h 2).executable
  have ok : Machine.Agree same (Tape.ofWord w n hn).w n :=
    fun i j hi hj => (agree i j hi hj).trans (Tape.ofWord_eq w hn hi hj).symm
  have exec := (h 2).word_ram (Tape.ofWord w n hn,n) ⟨rfl,Bound.one (Fits.size n)⟩ ok
  have bound : p.rate*(n+1)+1 ≤ p.linear*n := by
    have := Nat.mul_le_mul_left p.rate (show n+1 ≤ 2*n by omega)
    rw [← Nat.mul_assoc, Nat.mul_comm p.rate 2] at this
    rw [VM.Executable.linear,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add this hn
  exact exec.mono bound (Nat.le_refl _)

end RAM.Solver

/-- The actual compiled solver returns both results in the first two
payload cells. The header at address zero records their count. -/
theorem run_word_ram {α : Type u} [DecidableEq α] (w : Nat → α) {n : Nat} (hn : 0 < n) :
    let p := Solver.executable
    VM.Halts (p.env (letterEq w) n) (VM.initial p.data [n])
      [(period w n).value,(solve w n).value] (p.linear*n) p.workspace := by
  have h := Solver.compiled Solver.impl w hn (same := letterEq w)
    (fun _ _ _ _ => by simp [letterEq])
  rw [Solver.output w hn] at h
  exact h

/-- Only the supplied equality test on valid input indices is required.
Classical equality below is used to instantiate the source theorems. -/
theorem oracle_word_ram {α : Type u} (w : Nat → α) {n : Nat} (hn : 0 < n)
    (same : Nat → Nat → Bool)
    (agree : ∀ i j, i < n → j < n → (same i j = true ↔ w i = w j)) :
    let a := Solver.executable
    ∃ p r, VM.Bits.Halts (a.env same n) (VM.initial a.data [n]) [p,r]
      (a.linear*n) a.workspace ∧
      Least (Period w n) p ∧ Least (Critical w n p) r ∧ r < p := by
  classical
  have h := Solver.compiled Solver.impl w hn agree
  rw [Solver.output w hn] at h
  obtain ⟨hp,hr,lt,_⟩ := main_result w hn
  exact ⟨_,_,h.bits,hp,hr,lt⟩

/-- The ROM, number of data cells, positive word width multiplier,
instruction coefficient and space in index words are independent of
the length, alphabet, word and choice of comparison implementation. -/
theorem word_ram_result :
    ∃ (rom : VM.ROM) (d k c s : Nat), 0 < k ∧
      ∀ (α : Type u) (w : Nat → α) (n : Nat), 0 < n →
        ∀ same : Nat → Nat → Bool,
          (∀ i j, i < n → j < n → (same i j = true ↔ w i = w j)) →
          ∃ p r, VM.Bits.Halts ⟨same,n,k,rom⟩ (VM.initial d [n]) [p,r] (c*n) s ∧
            Least (Period w n) p ∧ Least (Critical w n p) r ∧ r < p := by
  let a := Solver.executable
  have pos : 0 < a.scale := Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_max_right _ _)
  exact ⟨a.rom,a.data,a.scale,a.linear,a.workspace,pos,
    fun _ w _ hn same agree => oracle_word_ram w hn same agree⟩

/-- A single-output ROM agrees with the array routine on nonempty inputs. -/
theorem findCut_word_ram {α : Type u} [DecidableEq α] (a : Array α) (ha : 0 < a.size) :
    let p := Solver.cutExecutable
    ∃ r, findCut? a = some r ∧ VM.Bits.Halts (p.env (letterEq (arrayWord a ha)) a.size)
      (VM.initial p.data [a.size]) [r] (p.linear*a.size) p.workspace := by
  let w := arrayWord a ha
  have eq : SamePattern (Tape.ofWord w a.size ha).w w a.size :=
    fun _ _ hi hj => Tape.ofWord_eq w ha hi hj
  have exec := Solver.compiled Solver.cut_impl w ha (same := letterEq w)
    (fun _ _ _ _ => by simp [letterEq])
  simp only [Solver.cutOf,solve_same eq ha] at exec
  exact ⟨_,(findCut_spec a ha).1,exec.bits⟩

end Leftmost

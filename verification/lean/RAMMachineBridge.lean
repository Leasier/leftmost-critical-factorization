import RAMCalc
import RAMMachineBounds

/-!
# Uniform machines for resource-bounded tuple programs

Program, word-width multiplier and resource constants are chosen once,
before the input or the concrete equality oracle is supplied.
-/

namespace Leftmost.RAM

open Machine

variable {I X : Type} {C : Ctx I} {v : I → List Nat}

/-- The code and its proved constants contain no input-dependent data. -/
structure Program where
  code : Code
  k : Nat
  rate : Nat

def Program.space (p : Program) := Machine.space p.k p.code

def Program.config (p : Program) (same : Nat → Nat → Bool) (n : Nat) : Config :=
  ⟨same,n,p.k,p.code⟩

def Can.program (h : Can C v) : Program := ⟨h.code,h.k,factor h.k * h.ticks⟩

/-- Compile a compositional implementation to a machine with one fixed
program for the whole family of admissible inputs. -/
theorem Can.machine (h : Can C v) :
    ∀ i, C.ok i →
      ∀ same, Agree same (C.a i).w (C.a i).n →
        Halts (h.program.config same (C.a i).n) (C.arg i) (v i)
          (h.program.rate * (C.budget i + 1)) h.program.space := by
  intro i ok same hs
  obtain ⟨t, run, le⟩ := h.run i ok
  change Halts _ _ _ (factor h.k * h.ticks * _) _
  exact (execute run hs).mono (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ le)
    (Nat.le_refl _)

/-- Compile a routine whose initial argument fits the given fixed
register budget. -/
theorem Impl.machine {args : X → List Nat} {pre : Tape → X → Prop}
    {out : Tape → X → List Nat} {cost : Tape → X → Nat}
    (h : Impl args pre out cost) (input : Nat) :
    ∀ a x, pre a x → Bound a.n input (args x) →
      ∀ same, Agree same a.w a.n →
        let p := (h input).program
        Halts (p.config same a.n) (args x) (out a x) (p.rate * (cost a x + 1)) p.space :=
  fun a x pre b => (h input).machine (a, x) ⟨pre, b⟩

universe u
variable {α : Type u} [DecidableEq α]

/-- A logical name for a letter is its first position in the finite
input. This representation is used only to instantiate the proof over
natural numbers. The machine itself receives `letterEq`. -/
def Tape.ofWord (w : Nat → α) (n : Nat) (hn : 0 < n) : Tape where
  n := n
  pos := hn
  w i := ((List.range n).map w).idxOf (w (idx n i))
  pad i := by
    have le := idx_lt (n := n) (by omega) i
    rw [show idx n (idx n i) = idx n i from ite_eq_left le]

def letterEq (w : Nat → α) (i j : Nat) : Bool := decide (w i = w j)

theorem Tape.ofWord_eq (w : Nat → α) {n : Nat} (hn : 0 < n) {i j : Nat}
    (hi : i < n) (hj : j < n) :
    (Tape.ofWord w n hn).w i = (Tape.ofWord w n hn).w j ↔ w i = w j := by
  let xs := (List.range n).map w
  have back (a : Nat) (ha : a < n) : xs[xs.idxOf (w a)]? = some (w a) := by
    have m : w a ∈ xs := List.mem_map.mpr ⟨a, List.mem_range.mpr ha, rfl⟩
    have found := List.idxOf_lt_length_iff.mpr m
    rw [List.getElem?_eq_getElem found, List.getElem_idxOf found]
  change xs.idxOf (w (idx n i)) = xs.idxOf (w (idx n j)) ↔ _
  rw [show idx n i = i from ite_eq_left hi, show idx n j = j from ite_eq_left hj]
  constructor
  · intro eq
    have hit := back i hi
    rw [eq, back j hj] at hit
    exact (Option.some.inj hit).symm
  · exact congrArg xs.idxOf

/-- The oracle reads exactly two letters at valid positions. The
first-position table in `Tape.ofWord` never appears as machine input. -/
theorem letterEq_agree (w : Nat → α) {n : Nat} (hn : 0 < n) :
    Agree (letterEq w) (Tape.ofWord w n hn).w n := by
  intro i j hi hj
  rw [letterEq, decide_eq_true_eq, Tape.ofWord_eq w hn hi hj]

end Leftmost.RAM

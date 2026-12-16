import RAMQueryInterface

/-!
# Cost of a first successful test

A loop keeps a current index, remaining length and fixed parameters for a
test. The potential counts advances, so a successful early stop costs only
one final iteration. The test is implemented separately by a fixed program.
-/

namespace Leftmost.RAM.Seek

variable {I : Type}

abbrev Regs (I : Type) := Nat × Nat × I

def args (params : I → List Nat) (s : Regs I) := s.1 :: s.2.1 :: params s.2.2

def pre (params : I → List Nat) (k : Nat) (a : Tape) (s : Regs I) : Prop :=
  s.1 + s.2.1 ≤ a.n + 1 ∧ Bound a.n k (params s.2.2)

def bounded (params : I → List Nat) (k : Nat) :
    {b : Nat // ∀ a s, pre params k a s → Bound a.n b (args params s)} := by
  refine ⟨k + 2, ?_⟩
  rintro a ⟨j, f, i⟩ ⟨hi, bound⟩
  change j + f ≤ a.n + 1 at hi
  change Bound a.n k (params i) at bound
  have pos := a.pos
  have small (x : Nat) (hx : x ≤ a.n + 1) : Fits a.n (k + 2) x := by
    have h : Fits a.n 2 x := TimedScan.scaled_fits (k := 1) (by omega)
    exact h.mono (by omega)
  change Bound a.n (k + 2) (j :: f :: params i)
  refine ⟨Nat.add_le_add_right bound.1 2, ?_⟩
  intro x mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact small _ (by omega)
  rcases List.mem_cons.mp mem with rfl | mem
  · exact small _ (by omega)
  exact (bound.2 x mem).mono (by omega)

variable (P : Tape → I → Nat → Prop) [∀ a i, DecidablePred (P a i)]

def out (a : Tape) (s : Regs I) := [seek (P a s.2.2) s.1 s.2.1]

def pot (a : Tape) (s : Regs I) := seek (P a s.2.2) s.1 s.2.1 - s.1

def step (a : Tape) (s : Regs I) : Sum (List Nat) (Regs I) :=
  if s.2.1 = 0 then .inl [s.1]
  else if P a s.2.2 s.1 then .inl [s.1] else .inr (s.1 + 1, s.2.1 - 1, s.2.2)

theorem law (params : I → List Nat) (k : Nat) :
    Law (pre params k) (out P) (pot P) (fun _ _ => 0) (step P) := by
  rintro a ⟨j, f, i⟩ ⟨size, bound⟩
  change j + f ≤ a.n + 1 at size
  cases f with
  | zero => exact ⟨rfl, Nat.zero_le _⟩
  | succ f =>
    by_cases hit : P a i j <;>
      simp only [step, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, out, pot, seek, hit]
    · exact ⟨trivial, Nat.zero_le _⟩
    · have := (seek_spec (P a i) (j + 1) f).1
      exact ⟨⟨show j + 1 + f ≤ a.n + 1 by omega, bound⟩, trivial, by omega⟩

end Leftmost.RAM.Seek

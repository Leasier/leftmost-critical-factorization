import RAMQueryCost
import RAMQueryInterface

/-!
# One-step laws for the three search loops

The initial fuel suffices in all three procedures. The corresponding
lower bounds on the amount still available imply that an active step
has positive fuel, so the machine need not carry or test this counter.
-/

namespace Leftmost.RAM.Query

open PrimitiveOps

private theorem regs {a : Tape} {xs : List Nat}
    (len : xs.length ≤ 8) (h : ∀ x ∈ xs, x ≤ 2 * a.n) : Bound a.n 8 xs := by
  refine ⟨len, ?_⟩
  intro x hx
  have small : Fits a.n 2 x := TimedScan.scaled_fits (k := 1) (h x hx)
  exact small.mono (by decide)

namespace Border

structure State where
  n : Nat
  L : Nat
  best : Nat
  fuel : Nat

def args (s : State) := [s.n, s.L, s.best]

def pre (a : Tape) (s : State) : Prop :=
  s.n = a.n ∧ 0 < s.L ∧ s.L ≤ 2 * s.n ∧ s.best ≤ s.n ∧ s.n ≤ s.fuel + s.L

def call (a : Tape) (s : State) :=
  borderStep a.w s.n s.L (min (2 * s.L - 1) (s.n - 1))

def result (a : Tape) (s : State) := periodLoop a.w s.n s.fuel s.L s.best 0

def out (a : Tape) (s : State) := [(result a s).value]

def pot (a : Tape) (s : State) := (result a s).work

def fee (a : Tape) (s : State) := if s.L < s.n then (call a s).work else 0

def step (a : Tape) (s : State) : Sum (List Nat) State :=
  if s.L < s.n then
    .inr ⟨s.n, 2 * s.L, max s.best (call a s).value, s.fuel - 1⟩
  else .inl [s.n - s.best]

def bounded : {k : Nat // ∀ a s, pre a s → Bound a.n k (args s)} := by
  refine ⟨8, ?_⟩
  rintro a s ⟨eq, _, hl, hb, _⟩
  apply regs (by simp [args])
  simp [args]
  omega

theorem law : Law pre out pot fee step := by
  rintro a ⟨n,L,best,f⟩ ⟨eq, pos, cap, small, clock⟩
  dsimp only at *
  cases f with
  | zero =>
    have stop : ¬ L < n := by omega
    simp [step, fee, stop, out, result, periodLoop]
  | succ f =>
    by_cases go : L < n
    · let H := min (2 * L - 1) (n - 1)
      have bound := (borderStep_bounds a.w (by omega : H ≤ n) (by omega : H < 2 * L)).1
      unfold H at bound
      simp only [step, fee, go, ↓reduceIte, call, out, pot, result, period_next a.w f best go,
        Nat.add_sub_cancel, pre]
      exact ⟨⟨eq, by omega, by omega, by omega, by omega⟩, trivial, by omega⟩
    · simp [step, fee, go, out, result, periodLoop]

end Border

namespace Prefix

structure State where
  n : Nat
  p : Nat
  lo : Nat
  L : Nat
  best : Nat
  fuel : Nat

def args (s : State) := [s.n, s.p, s.lo, s.L, s.best]

def pre (a : Tape) (s : State) : Prop :=
  s.n = a.n ∧ s.p ≤ s.n ∧ s.lo ≤ 2 * s.n ∧ 0 < s.L ∧ s.L ≤ s.n ∧
    s.best ≤ s.n ∧ s.p + s.n ≤ s.fuel + s.lo + s.L

def call (a : Tape) (s : State) :=
  blockMax a.w s.n s.lo (min s.p (s.lo + s.L)) s.L

def result (a : Tape) (s : State) := prefixLoop a.w s.n s.p s.fuel s.lo s.L s.best 0

def out (a : Tape) (s : State) := [(result a s).value]

def pot (a : Tape) (s : State) := (result a s).work

def fee (a : Tape) (s : State) := if s.lo < s.p then (call a s).work else 0

def step (a : Tape) (s : State) : Sum (List Nat) State :=
  if s.lo < s.p then
    let q := call a s
    let grow := q.value = 2 * s.L
    .inr ⟨s.n, s.p, if grow then s.lo else s.lo + s.L, if grow then 2 * s.L else s.L,
      max s.best q.value, s.fuel - 1⟩
  else .inl [s.best]

def bounded : {k : Nat // ∀ a s, pre a s → Bound a.n k (args s)} := by
  refine ⟨8, ?_⟩
  rintro a s ⟨eq, hp, hl, _, hc, hb, _⟩
  apply regs (by simp [args])
  simp [args]
  omega

theorem law : Law pre out pot fee step := by
  rintro a ⟨n,p,lo,L,best,f⟩ ⟨eq, hp, hl, pos, cap, small, clock⟩
  dsimp only at *
  cases f with
  | zero =>
    have stop : ¬ lo < p := by omega
    simp [step, fee, stop, out, result, prefixLoop]
  | succ f =>
    by_cases go : lo < p
    · have bound : (blockMax a.w n lo (min p (lo + L)) L).value ≤ n := by
        rcases (blockMax_spec a.w cap (Nat.min_le_right p (lo + L))).1 with
          zero | ⟨_, _, _, _, hi, _⟩ <;> omega
      simp only [step, fee, go, ↓reduceIte, call, out, pot, result,
        prefix_next a.w n f L best go, Nat.add_sub_cancel, pre]
      refine ⟨?_, rfl, Nat.le_refl _⟩
      by_cases grow : (blockMax a.w n lo (min p (lo + L)) L).value = 2 * L <;>
        simp only [grow, ↓reduceIte] <;>
          exact ⟨eq, hp, by omega, by omega, by omega, by omega, by omega⟩
    · simp [step, fee, go, out, result, prefixLoop]

end Prefix

namespace LocalSearch

structure State where
  n : Nat
  p : Nat
  c : Nat
  L : Nat
  fuel : Nat

def args (s : State) := [s.n, s.p, s.c, s.L]

def pre (a : Tape) (s : State) : Prop :=
  s.n = a.n ∧ Least (Period a.w s.n) s.p ∧ s.c ≤ s.n ∧ 0 < s.L ∧
    s.L ≤ s.p ∧ s.p < s.fuel + s.L

def call (a : Tape) (s : State) :=
  localStep a.w s.n s.c s.p s.L (min (2 * s.L - 1) s.n)

def result (a : Tape) (s : State) := localLoop a.w s.n s.c s.p s.fuel s.L 0

def out (a : Tape) (s : State) := [(result a s).value]

def pot (a : Tape) (s : State) := (result a s).work

def fee (a : Tape) (s : State) := (call a s).work

def step (a : Tape) (s : State) : Sum (List Nat) State :=
  let q := call a s
  if q.value ≤ s.n then .inl [q.value]
  else .inr ⟨s.n, s.p, s.c, 2 * s.L, s.fuel - 1⟩

def bounded : {k : Nat // ∀ a s, pre a s → Bound a.n k (args s)} := by
  refine ⟨8, ?_⟩
  rintro a s ⟨eq, hp, hc, _, hl, _⟩
  have := hp.1.2.1
  apply regs (by simp [args])
  simp [args]
  omega

theorem law : Law pre out pot fee step := by
  rintro a ⟨n,p,c,L,f⟩ ⟨eq, hp, hc, pos, cap, clock⟩
  dsimp only at *
  cases f with
  | zero => omega
  | succ f =>
    let H := min (2 * L - 1) n
    by_cases done : (localStep a.w n c p L H).value ≤ n
    · unfold H at done
      simp [step, call, out, pot, result, fee, local_next, done]
    · have under := (localStep_bounds hp hc pos (by omega : H < 2 * L)
        (Nat.min_le_right _ _) cap).2.2 (by omega)
      have := hp.1.2.1
      unfold H at done under
      simp only [step, fee, call, out, pot, result, local_next, done, ↓reduceIte,
        Nat.add_sub_cancel, pre]
      exact ⟨⟨eq, hp, hc, by omega, by omega, by omega⟩, trivial, by omega⟩

end LocalSearch
end Leftmost.RAM.Query

import GSPeriods

/-!
# Finding a fourth power by matching the pattern against itself

Both searches are tail recursive. A tick is charged at every comparison
loop invocation, including its final bounds check, and at each alignment.
The counters are carried along the executed branches. The caller need
not know the number of alignments or matches.
-/

namespace Leftmost.GS

open Window PrimitiveOps

universe u
variable {α : Type u} {w : Nat → α} {a b x n m i d e r q : Nat}

variable [DecidableEq α] {s : Scope} {cost fuel : Nat}

/-- Extend the previously checked prefix up to the supplied bound. -/
def commonLoop (w : Nat → α) (a b i cost fuel : Nat) : Timed Nat :=
  match fuel with
  | 0 => ⟨i, cost+1⟩
  | k+1 =>
    if w (a+i) = w (b+i) then commonLoop w a b (i+1) (cost+1) k
    else ⟨i, cost+1⟩

def common (w : Nat → α) (a b n m : Nat) : Timed Nat :=
  commonLoop w a b m 0 (n-m)

structure Common (w : Nat → α) (a b n m cost : Nat) (out : Timed Nat) : Prop where
  lower : m ≤ out.value
  upper : out.value ≤ n
  copy : Same w a b out.value
  best : ∀ t, t ≤ n → Same w a b t → t ≤ out.value
  ticks : out.work + m = out.value + cost + 1

private theorem commonLoop_spec (known : Same w a b m) (remaining : m+fuel = n) :
    Common w a b n m cost (commonLoop w a b m cost fuel) := by
  induction fuel generalizing m cost with
  | zero =>
    rw [commonLoop]
    refine ⟨Nat.le_refl _, show m ≤ n by omega, known, ?_, ?_⟩
    · intro t le _
      exact show t ≤ m by omega
    · change cost+1+m = m+cost+1
      omega
  | succ k ih =>
    rw [commonLoop]
    split
    · rename_i eq
      have extended : Same w a b (m+1) := by
        intro i lo
        by_cases isLast : i = m
        · exact isLast.symm ▸ eq
        · exact known i (by omega)
      have p := ih (m := m+1) (cost := cost+1) extended (by omega)
      refine ⟨Nat.le_trans (Nat.le_succ _) p.lower, p.upper, p.copy, p.best, ?_⟩
      have := p.ticks
      omega
    · rename_i ne
      refine ⟨Nat.le_refl _, show m ≤ n by omega, known, ?_, ?_⟩
      · intro t _ h
        exact Nat.le_of_not_gt (fun gt => ne (h m gt))
      · change cost+1+m = m+cost+1
        omega

theorem common_spec (known : Same w a b m) (bound : m ≤ n) :
    Common w a b n m 0 (common w a b n m) :=
  commonLoop_spec known (by omega)

omit [DecidableEq α] in
theorem Power.copy (p : Power w a n d) (len : q ≤ 3*d) : Same w a (a+d) q :=
  p.band.copy (Nat.le_refl _) (by omega)

/-- Report zero on exhaustion. Only periods beyond the existing scope
are tested. The initial matched length is zero, and subsequent calls
retain part of it exactly as in the final text search. -/
def rootsLoop (w : Nat → α) (a n : Nat) (s : Scope) (d m cost fuel : Nat) : Timed Nat :=
  match fuel with
  | 0 => ⟨0, cost+1⟩
  | k+1 =>
    if 4*d ≤ n then
      let l := common w a (a+d) (3*d) m
      let total := cost+l.work+1
      if l.value = 3*d then ⟨d, total⟩
      else
        let t := move s l.value
        rootsLoop w a n s (d+t.step) t.keep total k
    else ⟨0, cost+1⟩

def roots (w : Nat → α) (a n : Nat) (s : Scope) : Timed Nat :=
  rootsLoop w a n s (s.extent-s.root+1) 0 0 (n+1)

/-- In particular, a successful search for period `d` costs `O(d)` even
if the pattern is much longer. -/
def Result (w : Nat → α) (a n : Nat) (s : Scope) (out : Timed Nat) : Prop :=
  (out.value = 0 ∧ Clear w a n s (n+1) ∧ out.work ≤ 11*(n+1)) ∨
  (Found w a n s out.value ∧ out.work ≤ 11*out.value)

private structure Searching (w : Nat → α) (a n : Nat) (s : Scope)
    (d m cost fuel : Nat) : Prop where
  pos : 0 < d
  upper : d ≤ n+1
  beyond : s.extent < d+s.root
  clear : Clear w a n s d
  copy : Same w a (a+d) m
  kept : m ≤ 3*d
  spent : cost ≤ 6*d+m
  enough : n < d+fuel

omit [DecidableEq α] in
private theorem Searching.done (state : Searching w a n s d m cost fuel)
    (stop : n < 4*d) : Result w a n s ⟨0, cost+1⟩ := by
  refine Or.inl ⟨rfl, ?_, ?_⟩
  · intro e p _
    have := p.fits
    exact state.clear e p (by omega)
  · change cost+1 ≤ 11*(n+1)
    have := state.spent
    have := state.kept
    have := state.upper
    omega

omit [DecidableEq α] in
private theorem Searching.advance (state : Searching w a n s d m cost (fuel+1))
    (active : Active w a n s) (bound : 4*d ≤ n) {l : Timed Nat}
    (common : Common w a (a+d) (3*d) m 0 l) (failed : l.value ≠ 3*d) :
    let t := move s l.value
    Searching w a n s (d+t.step) t.keep (cost+l.work+1) fuel := by
  have pos := state.pos
  have len := common.upper
  have shift := safe active state.clear (q := l.value) (by omega) (by omega)
  have step := shift.pos
  have size := shift.size
  have beyond := state.beyond
  have fuelBound := state.enough
  refine ⟨by omega, by omega, by omega, ?_, ?_, by omega, ?_, by omega⟩
  · intro e p limit
    rcases Nat.lt_trichotomy e d with old | now | new
    · exact state.clear _ p old
    · subst e
      exact False.elim (failed (Nat.le_antisymm len
        (common.best _ (Nat.le_refl _) (p.copy (Nat.le_refl _)))))
    · have per := Band.of_overlap common.copy (p.copy (by omega)) (by omega)
      have := shift.least _ (by omega) per
      omega
  · rw [← Nat.add_assoc]
    exact shift.reuse _ common.copy
  · have := state.spent
    have := common.ticks
    have := shift.work
    omega

private theorem rootsLoop_spec (active : Active w a n s)
    (state : Searching w a n s d m cost fuel) :
    Result w a n s (rootsLoop w a n s d m cost fuel) := by
  induction fuel generalizing d m cost with
  | zero =>
    rw [rootsLoop]
    exact state.done (by have := state.enough; omega)
  | succ fuel ih =>
    rw [rootsLoop]
    split
    · rename_i bound
      have l := common_spec state.copy state.kept
      simp only
      split
      · rename_i hit
        have copy := l.copy
        rw [hit] at copy
        have per := Band.of_copy copy
        have pos := state.pos
        have power : Power w a n d := ⟨pos, bound, per.sub (by omega) (by omega)⟩
        refine Or.inr ⟨⟨power, state.beyond, state.clear⟩, ?_⟩
        change cost+(common w a (a+d) (3*d) m).work+1 ≤ 11*d
        have := state.spent
        have := l.ticks
        omega
      · rename_i failed
        exact ih (state.advance active bound l failed)
    · rename_i done
      exact state.done (by omega)

theorem roots_spec (active : Active w a n s) : Result w a n s (roots w a n s) := by
  have le : s.extent ≤ n := by
    rcases active with h | f
    · subst s; exact Nat.zero_le _
    · exact f.upper
  apply rootsLoop_spec active
  refine ⟨by omega, by omega, by omega, ?_, ?_, by omega, by omega, by omega⟩
  · intro e p old
    have := p.pos
    omega
  · exact fun i hi => False.elim (Nat.not_lt_zero i hi)

end Leftmost.GS

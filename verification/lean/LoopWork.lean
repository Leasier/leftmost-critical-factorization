import ScanWork

/-!
# Relating the packed loop to the amortized trace

The witness `Follows` records only what is needed to charge the evaluation
to positions in a trace. It is a proposition and is never passed to the
evaluator. The final equality test is charged separately, outside the trace.
-/

namespace Leftmost.TimedScan

open PrimitiveOps Amortized

universe u
variable {α : Type u} [DecidableEq α] {w : Nat → α}
variable {n p r fuel : Nat} {s : State} {weights next : Nat → Nat}

/-- The loop reaches cut `r` with enough fuel for its last query.
Positions skipped by any advance require no witness and incur no work. -/
inductive Follows (w : Nat → α) (n p : Nat) (weights next : Nat → Nat) (r : Nat) :
    Nat → State → Prop where
  | stop {fuel : Nat} {s : State} (endCut : s.cut = r) (equal : mu w n s.cut = p) :
      Follows w n p weights next r (fuel+1) s
  | move {fuel : Nat} {s : State} (before : s.cut < r) (diff : mu w n s.cut ≠ p)
      (succ : next s.cut = (step w n p s.cut s.table (mu w n s.cut)).cut)
      (advance : s.cut < next s.cut) (weight : mu w n s.cut = max 1 (weights s.cut))
      (tail : Follows w n p weights next r fuel (step w n p s.cut s.table (mu w n s.cut))) :
      Follows w n p weights next r (fuel+1) s

/-- The evaluator accumulates work in tail position. The number of levels
is invariant, including through long stretches of unit-period queries. -/
private def loopAt (w : Nat → α) (n p levels : Nat) : Nat → State → Nat → Timed State
  | 0, s, acc => ⟨s, acc⟩
  | fuel+1, s, acc =>
    let d := localPeriod w n p s.cut
    if d.value = p then ⟨s, acc+d.work+1⟩
    else
      let t := stepAt w n levels s.cut s.table d.value
      loopAt w n p levels fuel t.value (acc+d.work+t.work+1)

/-- Compute the number of levels once, outside the tail recursion. -/
def loopCall (w : Nat → α) (n p : Nat) :=
  loopAt w n p (p.log2+1)

theorem loopCall_succ (w : Nat → α) (n p fuel : Nat) (s : State) (acc : Nat) :
    loopCall w n p (fuel+1) s acc =
      let d := localPeriod w n p s.cut
      if d.value = p then ⟨s, acc+d.work+1⟩
      else
        let t := stepCall w n p s.cut s.table d.value
        loopCall w n p fuel t.value (acc+d.work+t.work+1) := by
  rw [loopCall, loopAt]
  rfl

theorem loopCall_value (hp : Least (Period w n) p) (hle : r ≤ n)
    (follows : Follows w n p weights next r fuel s) (acc : Nat) :
    (loopCall w n p fuel s acc).value = loop w n p fuel s := by
  induction follows generalizing acc with
  | stop endCut equal =>
    rw [loopCall_succ, loop]
    simp only [localPeriod_eq hp (show _ ≤ n from endCut ▸ hle), equal, ite_true]
  | move before diff _ _ _ _ ih =>
    rw [loopCall_succ, loop]
    simp only [localPeriod_eq hp (Nat.le_of_lt (Nat.lt_of_lt_of_le before hle)), diff,
      ↓reduceIte, stepCall_value]
    exact ih _

theorem Follows.cut (follows : Follows w n p weights next r fuel s) :
    (loop w n p fuel s).cut = r := by
  induction follows with
  | stop endCut equal => simpa only [loop, equal, ↓reduceIte] using endCut
  | move _ diff _ _ _ _ ih => simpa only [loop, diff, ↓reduceIte] using ih

private theorem charge_step {i : Nat} (advance : i < next i) (m : Nat) (weights : Nat → Nat) :
    scanUnits weights next i m +
      stepUnits (max 1 (weights i)) (next i - i) (changes i (next i) m) ≤
    scanUnits weights next (next i) m :=
  total_mono (fun j => stepUnits (max 1 (weights j)) (next j - j) (changes j (next j) m))
    (show i+1 ≤ next i from advance)

/-- A nonterminal step is paid for by its cut. For a longer jump any extra
positions in the sum can only increase the budget. -/
theorem loopCall_work (hp : Least (Period w n) p) (hle : r ≤ n)
    (follows : Follows w n p weights next r fuel s) (acc : Nat) :
    (loopCall w n p fuel s acc).work + 3000 * scanUnits weights next s.cut (p.log2+1) ≤
      acc + 3000 * (scanUnits weights next r (p.log2+1) + p + 1) := by
  induction follows generalizing acc with
  | @stop _ s endCut equal =>
    have hs : s.cut ≤ n := by omega
    have finalCost := localPeriod_work hp hs
    rw [equal] at finalCost
    rw [loopCall_succ]
    simp only [localPeriod_eq hp hs, equal, ↓reduceIte]
    rw [← endCut]
    omega
  | @move _ s before diff succ advance weight _ ih =>
    have hs : s.cut ≤ n := by omega
    have payment := charge_step advance (p.log2+1) weights
    rw [← weight, succ] at payment
    have stepCost := stepCall_work (table := s.table) hp hs rfl
    dsimp only at stepCost
    rw [loopCall_succ]
    simp only [localPeriod_eq hp hs, diff, ↓reduceIte, stepCall_value]
    have tail := ih (acc + (localPeriod w n p s.cut).work +
      (stepCall w n p s.cut s.table (mu w n s.cut)).work + 1)
    omega

end Leftmost.TimedScan

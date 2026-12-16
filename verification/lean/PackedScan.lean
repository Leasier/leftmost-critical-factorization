import Transition
import Equality

/-!
# Correctness and space for the packed scan

The fuel in `loop` is a termination bound. The scan visits the least critical
cut before fuel runs out, even if the targets never trigger. `history` is
a proof device for the later time analysis. The evaluator never builds it.
-/

namespace Leftmost

universe u v
variable {α : Type u} [DecidableEq α] {w : Nat → α}
variable {n p r i j t fuel : Nat} {st : State}

/-- Sufficient fuel gives the correct terminal state. This also proves the
bit bound throughout execution by induction with `step_correct`. -/
theorem loop_correct (pr : Problem w n p r) (ok : Invariant w n p r st)
    (gas : r < st.cut + fuel) :
    (loop w n p fuel st).cut = r ∧ Invariant w n p r (loop w n p fuel st) := by
  induction fuel generalizing st with
  | zero => have := ok.bound; omega
  | succ k ih =>
    rw [loop]
    dsimp only
    split
    · next hp =>
      have hle := pr.first.2 st.cut ⟨Nat.le_trans ok.bound pr.first.1.1,
        hp ▸ mu_spec w pr.positive st.cut⟩
      exact ⟨Nat.le_antisymm ok.bound hle, ok⟩
    · next hne =>
      have ir : st.cut < r := Nat.lt_of_le_of_ne ok.bound (by
        intro e
        exact hne (by rw [e, pr.answer]))
      obtain ⟨h, next, _⟩ := step_correct pr ok ir (mu_spec w pr.positive _)
      have move := Nat.lt_of_le_of_lt h.start h.progress
      exact ih next (by omega)

theorem Problem.result (pr : Problem w n p r) :
    (runPacked w n p).cut = r ∧ Invariant w n p r (runPacked w n p) := by
  obtain ⟨_, rp, pn⟩ := pr.range
  exact loop_correct pr (initial_valid pr) (by omega)

theorem leftmostCut_correct (w : Nat → α) (hn : 0 < n) :
    Least (Critical w n (globalPeriod w n)) (leftmostCut w n) := by
  have hp := globalPeriod_spec w hn
  obtain ⟨r, hr⟩ := exists_leftmost hp
  have pr : Problem w n (globalPeriod w n) r := ⟨hp, hr⟩
  unfold leftmostCut
  rwa [pr.result.1]

theorem leftmostCut_same {β : Type v} [DecidableEq β] {z : Nat → β}
    (eq : SamePattern w z n) (hn : 0 < n) : leftmostCut w n = leftmostCut z n :=
  eq.leftmost (globalPeriod_spec w hn) (globalPeriod_spec z hn)
    (leftmostCut_correct w hn) (leftmostCut_correct z hn)

/-- Evaluation indexed by cut position, including the positions jumped over.
At a skipped position the state does not change. -/
def history (w : Nat → α) (n p : Nat) : Nat → State
  | 0 => initial w n p
  | i+1 =>
    let prev := history w n p i
    if prev.cut = i then step w n p i prev.table (mu w n i) else prev

def visited (w : Nat → α) (n p i : Nat) : Prop := (history w n p i).cut = i

instance (w : Nat → α) (n p i : Nat) : Decidable (visited w n p i) :=
  inferInstanceAs (Decidable ((history w n p i).cut = i))

def weightAt (w : Nat → α) (n p i : Nat) : Nat :=
  if visited w n p i ∧ 1 < mu w n i then mu w n i else 0

def successor (w : Nat → α) (n p i : Nat) : Nat :=
  if visited w n p i then (history w n p (i+1)).cut else i

def endpointAt (w : Nat → α) (n i : Nat) := extend w n i (mu w n i)
def thresholdAt (w : Nat → α) (n i : Nat) := reach w n (mu w n i) (endpointAt w n i)
def slotsAt (w : Nat → α) (n p i : Nat) := readSlot (history w n p i).table

theorem step_history (h : visited w n p i) :
    history w n p (i+1) = step w n p i (history w n p i).table (mu w n i) := by
  rw [history]
  exact ite_eq_left h

theorem skip_history (h : ¬ visited w n p i) : history w n p (i+1) = history w n p i := by
  rw [history]
  exact ite_eq_right h

theorem initial_history (start : i ≤ (initial w n p).cut) :
    history w n p i = initial w n p := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [history, ih (by omega)]
    exact ite_eq_right (by omega)

theorem Problem.invariant (pr : Problem w n p r) (ir : i ≤ r) :
    Invariant w n p r (history w n p i) ∧ i ≤ (history w n p i).cut := by
  induction i with
  | zero => exact ⟨initial_valid pr, Nat.zero_le _⟩
  | succ i ih =>
    obtain ⟨ok, lo⟩ := ih (by omega)
    by_cases hit : visited w n p i
    · have hi : (history w n p i).cut = i := hit
      have before : (history w n p i).cut < r := by omega
      obtain ⟨h, ok', _⟩ := step_correct pr ok before
        (mu_spec w pr.positive (history w n p i).cut)
      rw [hi] at ok' h
      have move := Nat.lt_of_le_of_lt h.start h.progress
      rw [step_history hit]
      exact ⟨ok', move⟩
    · rw [skip_history hit]
      unfold visited at hit
      exact ⟨ok, by omega⟩

theorem Problem.visit_step (pr : Problem w n p r) (ir : i < r) (hit : visited w n p i) :
    let q := (history w n p (i+1)).cut
    Advance w n i (mu w n i) (endpointAt w n i) q ∧
    slotsAt w n p (i+1) = updated w n i (mu w n i) (endpointAt w n i) q (slotsAt w n p i) := by
  have hi : (history w n p i).cut = i := hit
  have ok := (pr.invariant (Nat.le_of_lt ir)).1
  obtain ⟨h, _, vals⟩ := step_correct pr ok (by omega) (mu_spec w pr.positive _)
  rw [hi] at h vals
  unfold slotsAt
  rw [step_history hit]
  exact ⟨h, vals⟩

theorem Problem.visit_records (pr : Problem w n p r) (ir : i ≤ r) (hit : visited w n p i) :
    Records w n i (slotsAt w n p i) := by
  have h := (pr.invariant ir).1.records
  rw [show (history w n p i).cut = i from hit] at h
  exact h

theorem Problem.history_mono (pr : Problem w n p r) (ij : i ≤ j) (jr : j ≤ r) :
    (history w n p i).cut ≤ (history w n p j).cut := by
  induction j with
  | zero =>
    rw [show i = 0 by omega]
    exact Nat.le_refl _
  | succ j ih =>
    by_cases eq : i = j+1
    · rw [eq]; exact Nat.le_refl _
    apply Nat.le_trans (ih (by omega) (by omega))
    by_cases hit : visited w n p j
    · rw [show (history w n p j).cut = j from hit]
      exact Nat.le_trans (Nat.le_succ _) (pr.invariant jr).2
    · rw [skip_history hit]; exact Nat.le_refl _

theorem Problem.moves (pr : Problem w n p r) : Amortized.Moves (successor w n p) r := by
  constructor
  · intro i ir
    unfold successor
    split
    · obtain ⟨inv, lo⟩ := pr.invariant (show i+1 ≤ r from ir)
      exact ⟨Nat.le_trans (Nat.le_succ i) lo, inv.bound⟩
    · exact ⟨Nat.le_refl _, Nat.le_of_lt ir⟩
  · intro i j ir ij h
    unfold successor at *
    split at h
    · have bj := (pr.invariant (show i+1 ≤ r from ir)).1.bound
      have := pr.history_mono (show i+1 ≤ j by omega) (by omega)
      exact ite_eq_right (by unfold visited; omega)
    · omega

theorem Problem.after (pr : Problem w n p r) (ij : i < j) (jr : j ≤ r)
    (hj : visited w n p j) : (history w n p (i+1)).cut ≤ j := by
  have := pr.history_mono (show i+1 ≤ j by omega) jr
  exact Nat.le_trans this (Nat.le_of_eq hj)

theorem weight_pos {w : Nat → α} : 0 < weightAt w n p i ↔ visited w n p i ∧ 1 < mu w n i := by
  unfold weightAt
  split <;> simp_all <;> omega

theorem weight_eq (pos : 0 < weightAt w n p i) : weightAt w n p i = mu w n i :=
  ite_eq_left (weight_pos.mp pos)

theorem weight_le (w : Nat → α) (n p i : Nat) : weightAt w n p i ≤ mu w n i := by
  unfold weightAt
  split <;> omega

theorem Problem.weight_bound (pr : Problem w n p r) (i : Nat) (_ir : i < r) :
    weightAt w n p i ≤ p :=
  Nat.le_trans (weight_le w n p i) ((mu_spec w pr.positive i).2 _ (pr.period.1.localAt i))

theorem Problem.active (pr : Problem w n p r) (ir : i < r) (pos : 0 < weightAt w n p i) :
    Event w n i (mu w n i) (endpointAt w n i) := by
  obtain ⟨hi, big⟩ := weight_pos.mp pos
  exact (pr.visit_step ir hi).1.event big

end Leftmost

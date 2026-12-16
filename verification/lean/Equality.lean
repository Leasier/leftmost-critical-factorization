import Threshold

/-!
# Invariance under a change of alphabet

Only the equality pattern on the given prefix matters. In particular, an
example over a small finite alphabet represents every word of the same
length inducing the same equivalence relation on positions.
-/

namespace Leftmost

universe u v
variable {α : Type u} {β : Type v} {w : Nat → α} {z : Nat → β}
variable {n i j c d e p q k : Nat}

def SamePattern (w : Nat → α) (z : Nat → β) (n : Nat) : Prop :=
  ∀ i j, i < n → j < n → (w i = w j ↔ z i = z j)

namespace SamePattern

private theorem least_iff {P Q : Nat → Prop} (eq : ∀ t, P t ↔ Q t) :
    Least P d ↔ Least Q d := by
  unfold Least
  simp only [eq]

theorem period (eq : SamePattern w z n) : Period w n d ↔ Period z n d := by
  unfold Period
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun t => ?_
  exact forall_congr' fun ht => eq _ _ (by omega) ht

theorem localPeriod (eq : SamePattern w z n) : Local w n c d ↔ Local z n c d := by
  unfold Local
  refine and_congr_right fun _ => forall_congr' fun t => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun ht => ?_
  exact eq _ _ (by omega) ht

theorem repeated (eq : SamePattern w z n) : Repeated w n p k ↔ Repeated z n p k := by
  unfold Repeated
  refine exists_congr fun s => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => ?_
  exact eq _ _ (by omega) (by omega)

theorem critical (eq : SamePattern w z n) : Critical w n p c ↔ Critical z n p c :=
  and_congr_right fun _ => least_iff fun _ => eq.localPeriod

/-- Any two correct answers coincide, even across unrelated alphabets.
No equality test or order on either alphabet is needed for this statement. -/
theorem leftmost (eq : SamePattern w z n)
    (hw : Least (Period w n) p) (hz : Least (Period z n) q)
    (hc : Least (Critical w n p) c) (hd : Least (Critical z n q) d) : c = d := by
  have hp := ((least_iff fun _ => eq.period).mp hw).unique hz
  subst q
  exact ((least_iff fun _ => eq.critical).mp hc).unique hd

private theorem seek_eq {P Q : Nat → Prop} [DecidablePred P] [DecidablePred Q]
    (eq : ∀ t, i ≤ t → t < i+j → (P t ↔ Q t)) : seek P i j = seek Q i j := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [seek, seek]
    by_cases h : P i
    · rw [ite_eq_left h, ite_eq_left ((eq i (Nat.le_refl _) (by omega)).mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun ht => h ((eq i (Nat.le_refl _) (by omega)).mpr ht))]
      exact ih fun t lo hi => eq t (by omega) (by omega)

section Search
variable [DecidableEq α] [DecidableEq β]

theorem globalPeriod (eq : SamePattern w z n) :
    Leftmost.globalPeriod w n = Leftmost.globalPeriod z n :=
  seek_eq fun _ _ _ => eq.period

theorem repeatLength (eq : SamePattern w z n) :
    Leftmost.repeatLength w n p = Leftmost.repeatLength z n p := by
  unfold Leftmost.repeatLength lastWhere
  exact congrArg (n - ·) (seek_eq fun _ _ _ => eq.repeated)

theorem mu (eq : SamePattern w z n) : Leftmost.mu w n i = Leftmost.mu z n i :=
  seek_eq fun _ _ _ => eq.localPeriod

theorem extend (eq : SamePattern w z n) :
    Leftmost.extend w n i d = Leftmost.extend z n i d := by
  unfold Leftmost.extend
  apply seek_eq
  intro t lo hi
  exact not_congr (eq t (t+d) (by omega) (by omega))

theorem reach (eq : SamePattern w z n) :
    Leftmost.reach w n d i = Leftmost.reach z n d i := by
  unfold Leftmost.reach
  apply seek_eq
  intro t _ _
  rw [eq.mu]

end Search

end SamePattern
end Leftmost

import Leftmost

/-!
# Local periods and the geometry of squares

Zero-based, half-open intervals as in Section 2. The executable searches in this
file are specification-level reference functions. Their costs are separate from
the matching-based implementations in the appendices.
-/

namespace Leftmost

universe u
variable {α : Type u} {w : Nat → α} {l r n i j k d e p x H : Nat}

theorem Least.unique {P : Nat → Prop} (h : Least P i) (h' : Least P j) : i = j :=
  Nat.le_antisymm (h.2 _ h'.1) (h'.2 _ h.1)

/-- First satisfying index in `[i, i+fuel)`, or the right endpoint. -/
def seek (P : Nat → Prop) [DecidablePred P] (i fuel : Nat) : Nat :=
  match fuel with
  | 0 => i
  | f + 1 => if P i then i else seek P (i + 1) f

theorem seek_spec (P : Nat → Prop) [DecidablePred P] (i fuel : Nat) :
    i ≤ seek P i fuel ∧ seek P i fuel ≤ i + fuel ∧
    (seek P i fuel < i + fuel → P (seek P i fuel)) ∧
    ∀ t, i ≤ t → t < seek P i fuel → ¬ P t := by
  induction fuel generalizing i with
  | zero =>
    simp [seek]
    intro t lo hi
    omega
  | succ f ih =>
    rw [seek]
    split
    · rename_i h
      exact ⟨by omega, by omega, fun _ => h, fun t lo hi => by omega⟩
    · rename_i h
      obtain ⟨lo, hi, ok, prev⟩ := ih (i+1)
      refine ⟨by omega, by omega, fun hlt => ok (by omega), ?_⟩
      intro t ht hlt
      by_cases he : t = i
      · exact he.symm ▸ h
      exact prev t (by omega) hlt

theorem seek_le (P : Nat → Prop) [DecidablePred P] {i t : Nat}
    (fuel : Nat) (hi : i ≤ t) (ht : P t) : seek P i fuel ≤ t :=
  Nat.le_of_not_gt (fun h => (seek_spec P i fuel).2.2.2 t hi h ht)

theorem seek_least (P : Nat → Prop) [DecidablePred P] (i fuel : Nat)
    (hit : ∃ t, i ≤ t ∧ t < i + fuel ∧ P t) :
    Least (fun t => i ≤ t ∧ P t) (seek P i fuel) := by
  obtain ⟨t, lo, hi, ok⟩ := hit
  have spec := seek_spec P i fuel
  exact ⟨⟨spec.1, spec.2.2.1 (Nat.lt_of_le_of_lt (seek_le P fuel lo ok) hi)⟩,
    fun _ he => seek_le P fuel he.1 he.2⟩

/-- The greatest satisfying index at most `b`, or zero if none exists. -/
def lastWhere (P : Nat → Prop) [DecidablePred P] (b : Nat) :=
  b - seek (fun j => P (b-j)) 0 (b+1)

theorem lastWhere_spec (P : Nat → Prop) [DecidablePred P] (b : Nat)
    (hit : ∃ t, t ≤ b ∧ P t) :
    lastWhere P b ≤ b ∧ P (lastWhere P b) ∧
    ∀ t, t ≤ b → P t → t ≤ lastWhere P b := by
  obtain ⟨t, ht, ok⟩ := hit
  have rev (k : Nat) (hk : k ≤ b) (h : P k) : P (b-(b-k)) := by
    rwa [show b-(b-k) = k by omega]
  have spec := seek_least (fun j => P (b-j)) 0 (b+1)
    ⟨b-t, by omega, by omega, rev t ht ok⟩
  unfold lastWhere
  refine ⟨by omega, spec.1.2, ?_⟩
  intro k hk h
  have := spec.2 (b-k) ⟨Nat.zero_le _, rev k hk h⟩
  omega

/-- A run records the indices of the comparisons, excluding the right endpoint. -/
def Run (w : Nat → α) (l r d : Nat) : Prop :=
  ∀ i, l ≤ i → i < r → w i = w (i+d)

def Unbordered (w : Nat → α) (l d : Nat) : Prop :=
  ∀ e, 0 < e → e < d → ¬ Run w l (l+d-e) e

def slice (w : Nat → α) (l : Nat) : Nat → α := fun t => w (l+t)

/-- An internal non-unit event with a genuine mismatch at `H`. -/
structure Event (w : Nat → α) (n x d H : Nat) : Prop where
  weight : 1 < d
  least : Least (Local w n x) d
  left : d ≤ x
  start : x ≤ H
  stop : H+d < n
  run : Run w (x-d) H d
  mismatch : w H ≠ w (H+d)

section Reference

variable [DecidableEq α]

instance (w : Nat → α) (n d : Nat) : Decidable (Period w n d) :=
  decidable_of_iff (0 < d ∧ d ≤ n ∧ ∀ i, i < n-d → w i = w (i+d)) (by
    unfold Period
    simp only [Nat.lt_sub_iff_add_lt])

instance (w : Nat → α) (n i d : Nat) : Decidable (Local w n i d) :=
  decidable_of_iff (0 < d ∧ ∀ t, t < i → i-d ≤ t → t+d < n → w t = w (t+d))
    ⟨fun h => ⟨h.1, fun t a b => h.2 t b a⟩, fun h => ⟨h.1, fun t a b => h.2 t b a⟩⟩

instance (w : Nat → α) (n p k : Nat) : Decidable (Repeated w n p k) :=
  decidable_of_iff (∃ s, s < p ∧ 0 < s ∧ s+k ≤ n ∧ ∀ i, i < k → w i = w (i+s))
    ⟨fun ⟨s, a, b, h⟩ => ⟨s, b, a, h⟩, fun ⟨s, a, b, h⟩ => ⟨s, b, a, h⟩⟩

def globalPeriod (w : Nat → α) (n : Nat) := seek (Period w n) 1 n
def mu (w : Nat → α) (n i : Nat) := seek (Local w n i) 1 n
def repeatLength (w : Nat → α) (n p : Nat) := lastWhere (Repeated w n p) n

theorem globalPeriod_spec (w : Nat → α) (hn : 0 < n) :
    Least (Period w n) (globalPeriod w n) := by
  have h := seek_least (Period w n) 1 n ⟨n, hn, by omega, hn, Nat.le_refl _,
    fun i hi => by omega⟩
  exact ⟨h.1.2, fun d hd => h.2 d ⟨hd.1, hd⟩⟩

theorem mu_spec (w : Nat → α) (hn : 0 < n) (i : Nat) : Least (Local w n i) (mu w n i) := by
  have h := seek_least (Local w n i) 1 n
    ⟨n, hn, by omega, hn, fun t _ _ ht => by omega⟩
  exact ⟨h.1.2, fun d hd => h.2 d ⟨hd.1, hd⟩⟩

theorem repeatLength_spec (hp : Least (Period w n) p) (hp1 : 1 < p) :
    LongestRepeat w n p (repeatLength w n p) := by
  have hn := hp.1.2.1
  have z : Repeated w n p 0 := ⟨1, by omega, hp1, by omega, fun i hi => by omega⟩
  have h := lastWhere_spec (Repeated w n p) n ⟨0, Nat.zero_le _, z⟩
  refine ⟨h.2.1, ?_⟩
  intro i hi
  apply h.2.2 i _ hi
  obtain ⟨_, _, _, hle, _⟩ := hi
  omega

structure Threshold (w : Nat → α) (n x d H C N : Nat) : Prop extends Event w n x d H where
  cx : x ≤ C
  ch : C ≤ H
  hn : H < N
  nc : N < C+d
  atC : Least (Local w n C) d
  double : 2*d ≤ mu w n N
  small : ∀ y, C < y → y < N → 1 < mu w n y → 2*mu w n y < d
  below : ∀ y, C < y → y < N → mu w n y < d
  contained : ∀ y, C < y → y < N → y + mu w n y ≤ C + d

end Reference

/-! ## The two one-sided forms of Lemma 2.2 -/

theorem unbordered_left (hm : Least (Local w n i) d) (_hi : i ≤ n) (hl : d ≤ i) :
    Unbordered w (i-d) d := by
  intro e he hed run
  apply Nat.not_le_of_gt (show d-e < d by omega)
  apply hm.2
  refine ⟨by omega, ?_⟩
  intro t lo ht _
  have a := run (t-e) (by omega) (by omega)
  have b := hm.1.2 (t-e) (by omega) (by omega) (by omega)
  rw [show t-e+e = t by omega] at a
  rw [show t-e+d = t+(d-e) by omega] at b
  exact a.symm.trans b

theorem unbordered_right (hm : Least (Local w n i) d) (hr : i+d ≤ n) :
    Unbordered w i d := by
  intro e he hed run
  apply Nat.not_le_of_gt (show d-e < d by omega)
  apply hm.2
  refine ⟨by omega, ?_⟩
  intro t lo ht _
  have a := hm.1.2 t (by omega) ht (by omega)
  have b := run (t+(d-e)) (by omega) (by omega)
  rw [show t+(d-e)+e = t+d by omega] at b
  exact a.trans b.symm

theorem Unbordered.least (h : Unbordered w i d) (hd : 0 < d) (hl : d ≤ i)
    (hr : i+d ≤ n) (run : Run w (i-d) i d) : Least (Local w n i) d := by
  refine ⟨⟨hd, fun t lo ht _ => run t lo ht⟩, ?_⟩
  intro e he
  have pos := he.1
  apply Nat.le_of_not_gt
  intro hed
  apply h (d-e) (by omega) (by omega)
  intro t lo ht
  have a := he.2 (t-e) (by omega) (by omega) (by omega)
  have b := run (t-e) (by omega) (by omega)
  rw [show t-e+e = t by omega] at a
  rw [show t-e+d = t+(d-e) by omega] at b
  exact a.symm.trans b

theorem Unbordered.leastPeriod (h : Unbordered w i d) (hd : 0 < d) :
    Least (Period (slice w i) d) d := by
  refine ⟨⟨hd, Nat.le_refl _, fun t ht => by omega⟩, ?_⟩
  intro e he
  apply Nat.le_of_not_gt
  intro hlt
  apply h e he.1 hlt
  intro t lo ht
  have eq := he.2.2 (t-i) (by omega)
  unfold slice at eq
  rw [show i+(t-i) = t by omega, show i+(t-i+e) = t+e by omega] at eq
  exact eq

theorem Run.localAt (h : Run w l r d) (hd : 0 < d) (lo : l ≤ i-d) (hi : i ≤ r) :
    Local w n i d :=
  ⟨hd, fun t a b _ => h t (by omega) (by omega)⟩

/-! ## Gap lemma (Lemma 2.4)

For a crossing square of a different size, each forbidden interval gives a
proper period of a full unbordered half. No internality assumption on `j` is needed.
-/

theorem gap (hd : Least (Local w n i) d) (hl : d ≤ i) (hr : i+d ≤ n)
    (he : Least (Local w n j) e) (hij : i < j) (hj : j < i+d)
    (hc : j < i+e) (hne : e ≠ d) : 2*e < d ∨ 2*d ≤ e := by
  have dp := hd.1.1
  have ep := he.1.1
  apply Classical.byContradiction
  intro bad
  by_cases small : e < d
  · have hu := unbordered_right hd hr
    have endlt : j+e < i+d := by
      apply Nat.lt_of_not_ge
      intro h
      exact hu e ep small fun t lo hi => he.1.2 t (by omega) (by omega) (by omega)
    by_cases half : d = 2*e
    · -- The equality run of length e and its translate cover a whole half.
      apply hu e ep small
      intro t lo hi
      by_cases ht : t < j
      · exact he.1.2 t (by omega) ht (by omega)
      have a := he.1.2 (t-e) (by omega) (by omega) (by omega)
      have b := hd.1.2 (t-e) (by omega) (by omega) (by omega)
      rw [show t-e+e = t by omega] at a
      rw [show t-e+d = t+e by omega] at b
      exact a.symm.trans b
    · -- The two copies of the shorter half would overlap at distance d-e.
      apply unbordered_left he (by omega) (by omega) (d-e) (by omega) (by omega)
      intro t lo hi
      have a := hd.1.2 t (by omega) (by omega) (by omega)
      have b := he.1.2 (t+(d-e)) (by omega) (by omega) (by omega)
      rw [show t+(d-e)+e = t+d by omega] at b
      exact a.trans b.symm
  · by_cases inside : i+e ≤ j+d
    · apply unbordered_left he (by omega) (by omega) d dp (by omega)
      intro t lo hi
      exact hd.1.2 t (by omega) (by omega) (by omega)
    · -- The new window may run past the word. The overlap is still inside it.
      apply unbordered_left hd (by omega) hl (e-d) (by omega) (by omega)
      intro t lo hi
      have a := he.1.2 t (by omega) (by omega) (by omega)
      have b := hd.1.2 (t+(e-d)) (by omega) (by omega) (by omega)
      rw [show t+(e-d)+d = t+e by omega] at b
      exact a.trans b.symm

/-! ## Passing to factors and locating large periods -/

/-- Restriction to a factor cannot add a comparison. -/
theorem Local.restrict (h : Local w n i e) (ha : l ≤ i) (hr : l+d ≤ n) :
    Local (slice w l) d (i-l) e := by
  refine ⟨h.1, ?_⟩
  intro t lo ht he
  unfold slice
  rw [← Nat.add_assoc]
  exact h.2 _ (by omega) (by omega) (by omega)

/-- An internal witness in a factor remains feasible in the whole word. -/
theorem Local.embed (h : Local (slice w l) d i e) (hl : e ≤ i) (hr : i+e ≤ d) :
    Local w n (l+i) e := by
  refine ⟨h.1, ?_⟩
  intro t lo ht _
  have eq := h.2 (t-l) (by omega) (by omega) (by omega)
  unfold slice at eq
  rw [show l+(t-l) = t by omega, show l+(t-l+e) = t+e by omega] at eq
  exact eq

/-- A large local period inside the unbordered factor forces a large local
period in every context. Earlier small periods must end before its right end. -/
theorem Unbordered.barrier [DecidableEq α] (h : Unbordered w l d)
    (hd : 1 < d) (hr : l+d ≤ n) :
    ∃ z, l < z ∧ z < l+d ∧ d ≤ mu w n z ∧
      ∀ y, l ≤ y → y ≤ z → mu w n y < d → y + mu w n y < l+d := by
  have hn : 0 < n := by omega
  obtain ⟨j, hj, _, hcrit⟩ := exists_early_critical (h.leastPeriod (by omega))
  have pos : 0 < j := by
    by_cases hj0 : j = 0
    · subst j
      have := hcrit.2 1 ⟨by decide, fun t _ ht _ => by omega⟩
      omega
    omega
  refine ⟨l+j, by omega, by omega, ?_, ?_⟩
  · have hloc := (mu_spec w hn (l+j)).1.restrict (l := l) (by omega) hr
    rw [show l+j-l = j by omega] at hloc
    exact hcrit.2 _ hloc
  · intro y hy hyj he
    apply Nat.lt_of_not_ge
    intro bad
    have hloc := (mu_spec w hn y).1.restrict hy hr
    have := hcrit.2 _ (hloc.later (by omega) (by omega))
    omega

/-- Lemma 2.5. Repeatedly use the left unbordered half to move to an
earlier cut with no smaller weight, until the square crosses `i`. -/
theorem crossing [DecidableEq α] (w : Nat → α) (hn : 0 < n) (hij : i < j) (hj : j ≤ n)
    (he : 1 < mu w n j) : ∃ t, i < t ∧ t ≤ j ∧ t < i + mu w n t ∧ mu w n j ≤ mu w n t := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases hit : j < i + mu w n j
    · exact ⟨j, hij, Nat.le_refl _, hit, Nat.le_refl _⟩
    have hu := unbordered_left (mu_spec w hn j) hj (by omega)
    obtain ⟨z, hz, hz', hzmu, _⟩ := hu.barrier (n := n) he (by omega)
    obtain ⟨t, ht, ht', ht'', htmu⟩ := ih z (by omega) (by omega) (by omega) (by omega)
    exact ⟨t, ht, by omega, ht'', by omega⟩

/-- Lemma 2.6. The proof gives a strict right bound as well. -/
theorem containment [DecidableEq α] (hd : Least (Local w n i) d) (h1 : 1 < d)
    (hl : d ≤ i) (hr : i+d ≤ n) (hij : i < j) (_hj : j < i+d)
    (small : ∀ t, i < t → t ≤ j → mu w n t < d) :
    i-d ≤ j - mu w n j ∧ j + mu w n j < i+d := by
  obtain ⟨z, hz, _, hzmu, hb⟩ := (unbordered_right hd hr).barrier h1 hr
  have hjz : j < z := Nat.lt_of_not_ge (fun h => Nat.not_le_of_gt (small z hz h) hzmu)
  have he := small j hij (Nat.le_refl _)
  exact ⟨by omega, hb j (by omega) (by omega) he⟩

theorem Event.localAt (ev : Event w n x d H) (lo : x ≤ i) (hi : i ≤ H) :
    Local w n i d :=
  ev.run.localAt ev.least.1.1 (Nat.sub_le_sub_right lo d) hi

theorem Event.unique (a : Event w n x d H) (b : Event w n x d r) : H = r := by
  have ha := a.start
  have hb := b.start
  rcases Nat.lt_trichotomy H r with h | h | h
  · exact (a.mismatch (b.run H (by omega) h)).elim
  · exact h
  · exact (b.mismatch (a.run r (by omega) h)).elim

end Leftmost

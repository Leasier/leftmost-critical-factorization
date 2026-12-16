/-!
# The leftmost critical cut

A proof of the leftmost-cut characterization in `paper/main.tex` (Kosolobov's
Lemma 4). Positions and cuts are zero-based. A word is given by a function
`w` and a length `n`. Only positions strictly below `n` occur in comparisons.

To prove existence of an early critical cut we use the two opposite maximal
suffixes of Crochemore and Perrin. The order used in that existence proof
is auxiliary and imposes no order or decidable equality requirement on `α`.
-/

namespace Leftmost

universe u
variable {α : Type u} {w : Nat → α} {n p c d : Nat}

def Period (w : Nat → α) (n d : Nat) : Prop :=
  0 < d ∧ d ≤ n ∧ ∀ i, i + d < n → w i = w (i + d)

/-- The comparison window is `[max(0,c-d), min(c,n-d))`. -/
def Local (w : Nat → α) (n c d : Nat) : Prop :=
  0 < d ∧ ∀ i, c - d ≤ i → i < c → i + d < n → w i = w (i + d)

def Least (P : Nat → Prop) (d : Nat) : Prop :=
  P d ∧ ∀ e, P e → d ≤ e

def Critical (w : Nat → α) (n p c : Nat) : Prop :=
  c ≤ n ∧ Least (Local w n c) p

theorem Period.localAt (h : Period w n d) (c : Nat) : Local w n c d :=
  ⟨h.1, fun i _ _ hi => h.2.2 i hi⟩

/-! ## An early critical cut from opposite maximal suffixes -/

/-- At each position after a common prefix, the right suffix still has
a letter at least as large as the left one, if the left one has a letter. -/
private def SuffixLE (v : Nat → Int) (n i j : Nat) : Prop :=
  ∀ t, i + t < n → (∀ a, a < t → v (i + a) = v (j + a)) →
    j + t < n ∧ v (i + t) ≤ v (j + t)

private def MaxSuffix (v : Nat → Int) (n j : Nat) : Prop :=
  j < n ∧ ∀ i, SuffixLE v n i j

variable {v : Nat → Int} {i j k : Nat}

private theorem suffix_total (v : Nat → Int) (n i j : Nat) :
    SuffixLE v n i j ∨ SuffixLE v n j i := by
  by_cases h : SuffixLE v n i j
  · exact .inl h
  right
  intro t ht et
  apply Classical.byContradiction
  intro fail
  apply h
  intro s hs es
  rcases Nat.lt_trichotomy s t with hst | hst | hst
  · have := et s hst
    omega
  · subst s
    omega
  · have := es t hst
    omega

private theorem suffix_trans (hij : SuffixLE v n i j) (hjk : SuffixLE v n j k) :
    SuffixLE v n i k := by
  intro t ht et
  -- Where the two outer suffixes agree, the middle one must agree as well.
  have middle : ∀ a, a < t → v (i + a) = v (j + a) := by
    intro a ha
    induction a using Nat.strongRecOn with
    | ind a ih =>
      have e := hij a (by omega) (fun b hb => ih b hb (by omega))
      have f := hjk a e.1 (fun b hb => (ih b hb (by omega)).symm.trans (et b (by omega)))
      have := et a ha
      omega
  have e := hij t ht middle
  have f := hjk t e.1 (fun a ha => (middle a ha).symm.trans (et a ha))
  exact ⟨f.1, Int.le_trans e.2 f.2⟩

private theorem exists_maxSuffix (v : Nat → Int) (hn : 0 < n) :
    ∃ j, MaxSuffix v n j := by
  have best : ∀ m, ∃ j, j ≤ m ∧ ∀ i, i ≤ m → SuffixLE v n i j := by
    intro m
    induction m with
    | zero =>
      refine ⟨0, Nat.le_refl _, ?_⟩
      intro i hi
      have : i = 0 := by omega
      subst i
      exact fun _ h _ => ⟨h, Int.le_refl _⟩
    | succ m ih =>
      obtain ⟨j, hj, hmax⟩ := ih
      rcases suffix_total v n (m + 1) j with h | h
      · refine ⟨j, by omega, ?_⟩
        intro i hi
        by_cases e : i = m + 1
        · exact e.symm ▸ h
        · exact hmax i (by omega)
      · refine ⟨m + 1, Nat.le_refl _, ?_⟩
        intro i hi
        by_cases e : i = m + 1
        · subst i
          exact fun _ h' _ => ⟨h', Int.le_refl _⟩
        · exact suffix_trans (hmax i (by omega)) h
  obtain ⟨j, hj, hmax⟩ := best (n - 1)
  refine ⟨j, by omega, ?_⟩
  intro i
  by_cases h : i < n
  · exact hmax i (by omega)
  · intro t ht
    omega

/-- A local period at the start of a maximal suffix must reach past
the left end. Otherwise the earlier suffix at `c - d` is strictly larger. -/
private theorem maxSuffix_lt_period (h : MaxSuffix v n c) (hl : Local v n c d) :
    c < d := by
  have hc := h.1
  have hd := hl.1
  apply Nat.lt_of_not_ge
  intro hdc
  have agree : ∀ t, c + t < n → v (c - d + t) = v (c + t) := by
    intro t ht
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases htd : t < d
      · have e := hl.2 (c - d + t) (by omega) (by omega) (by omega)
        rwa [show c - d + t + d = c + t by omega] at e
      -- Compare both neighbours of the maximal suffix, at distance d.
      have left := h.2 (c - d) t (by omega) (fun a ha => ih a ha (by omega))
      have right := h.2 (c + d) (t - d) (by omega) (by
        intro a ha
        have e := ih (d + a) (by omega) (by omega)
        rw [show c - d + (d + a) = c + a by omega, ← Nat.add_assoc c d a] at e
        exact e.symm)
      rw [show c + d + (t - d) = c + t by omega,
          show c + (t - d) = c - d + t by omega] at right
      omega
  have := h.2 (c - d) (n - c) (by omega) (fun a ha => agree a (by omega))
  omega

/-- The later of the two maxima has no local period below the global one. -/
private theorem opposite_maxima {b : Nat} (h : MaxSuffix v n c)
    (h' : MaxSuffix (fun i => -v i) n b) (hbc : b ≤ c) (hl : Local v n c d) (hd : d ≤ n) :
    Period v n d := by
  have hcd := maxSuffix_lt_period h hl
  refine ⟨hl.1, hd, ?_⟩
  intro t ht
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases htc : t < c
    · exact hl.2 t (by omega) htc ht
    -- The induction hypothesis gives a common prefix at each maximum
    -- and its translate by d. At t the two orders force opposite inequalities.
    have compare : ∀ i, i ≤ t → ∀ a, a < t - i → v (i + d + a) = v (i + a) := by
      intro i hi a ha
      rw [show i + d + a = i + a + d by omega]
      exact (ih (i + a) (by omega) (by omega)).symm
    have e := h.2 (c + d) (t - c) (by omega) (compare c (by omega))
    have f := h'.2 (b + d) (t - b) (by omega)
      (fun a ha => congrArg Neg.neg (compare b (by omega) a ha))
    dsimp at f
    rw [show c + d + (t - c) = t + d by omega, show c + (t - c) = t by omega] at e
    rw [show b + d + (t - b) = t + d by omega, show b + (t - b) = t by omega] at f
    omega

private theorem critical_of_maxima {b : Nat} (hp : Least (Period w n) p)
    (encode : ∀ i j, i < n → j < n → (v i = v j ↔ w i = w j))
    (h : MaxSuffix v n c) (h' : MaxSuffix (fun i => -v i) n b) (hbc : b ≤ c) :
    c < p ∧ Critical w n p c := by
  have transfer : ∀ {d}, Local w n c d → Local v n c d := by
    intro d hd
    exact ⟨hd.1, fun i hlo hhi hi => (encode i _ (by omega) hi).mpr (hd.2 i hlo hhi hi)⟩
  have hl := hp.1.localAt c
  refine ⟨maxSuffix_lt_period h (transfer hl), Nat.le_of_lt h.1, hl, ?_⟩
  intro d hd
  by_cases hdn : d ≤ n
  · have hv := opposite_maxima h h' hbc (transfer hd) hdn
    exact hp.2 d ⟨hd.1, hdn, fun i hi => (encode i _ (by omega) hi).mp (hv.2.2 i hi)⟩
  · exact Nat.le_trans hp.1.2.1 (by omega)

/-- The early-cut instance of the Critical Factorization Theorem. -/
theorem exists_early_critical (hp : Least (Period w n) p) :
    ∃ c, c < p ∧ Critical w n p c := by
  classical
  -- Give each letter a distinct integer by choosing an occurrence.
  let rank (x : α) : Nat := if h : ∃ i, i < n ∧ w i = x then h.choose else 0
  have recover (i : Nat) (hi : i < n) : w (rank (w i)) = w i := by
    have h : ∃ j, j < n ∧ w j = w i := ⟨i, hi, rfl⟩
    unfold rank
    split
    · exact h.choose_spec.2
    · contradiction
  let v (i : Nat) : Int := rank (w i)
  have encode (i j : Nat) (hi : i < n) (hj : j < n) : v i = v j ↔ w i = w j := by
    constructor
    · intro e
      have eq : rank (w i) = rank (w j) := Int.ofNat_inj.mp e
      exact (recover i hi).symm.trans ((congrArg w eq).trans (recover j hj))
    · intro e
      simp only [v, e]
  have hn := Nat.lt_of_lt_of_le hp.1.1 hp.1.2.1
  obtain ⟨a, ha⟩ := exists_maxSuffix v hn
  obtain ⟨b, hb⟩ := exists_maxSuffix (fun i => -v i) hn
  rcases Nat.le_total b a with h | h
  · exact ⟨a, critical_of_maxima hp encode ha hb h⟩
  · have dual : MaxSuffix (fun i => - -v i) n a := by simpa using ha
    have enc' (i j : Nat) (hi : i < n) (hj : j < n) : -v i = -v j ↔ w i = w j := by
      rw [← encode i j hi hj]
      omega
    exact ⟨b, critical_of_maxima (v := fun i => -v i) hp enc' hb dual h⟩

/-! ## The first external local period after the repeated prefix -/

private theorem exists_least {P : Nat → Prop} (h : ∃ m, P m) : ∃ m, Least P m := by
  obtain ⟨m, hm⟩ := h
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases smaller : ∃ j, j < m ∧ P j
    · obtain ⟨j, hj, hj'⟩ := smaller
      exact ih j hj hj'
    · exact ⟨m, hm, fun j hj => Nat.le_of_not_gt (fun hlt => smaller ⟨j, hlt, hj⟩)⟩

theorem exists_period (w : Nat → α) (hn : 0 < n) : ∃ p, Least (Period w n) p :=
  exists_least ⟨n, hn, Nat.le_refl _, fun i hi => by omega⟩

theorem exists_local (w : Nat → α) (hn : 0 < n) (c : Nat) : ∃ d, Least (Local w n c) d :=
  exists_least ⟨n, hn, fun i _ _ hi => by omega⟩

theorem exists_leftmost (hp : Least (Period w n) p) : ∃ c, Least (Critical w n p) c := by
  obtain ⟨c, _, hc⟩ := exists_early_critical hp
  exact exists_least ⟨c, hc⟩

/-- A prefix of length `k` occurs at some shift strictly between 0 and `p`. -/
def Repeated (w : Nat → α) (n p k : Nat) : Prop :=
  ∃ s, 0 < s ∧ s < p ∧ s + k ≤ n ∧ ∀ i, i < k → w i = w (i + s)

def LongestRepeat (w : Nat → α) (n p k : Nat) : Prop :=
  Repeated w n p k ∧ ∀ l, Repeated w n p l → l ≤ k

theorem exists_longestRepeat (hp : Least (Period w n) p) (hp1 : 1 < p) :
    ∃ k, LongestRepeat w n p k := by
  have hn := hp.1.2.1
  have zero : Repeated w n p 0 := ⟨1, by omega, hp1, by omega, fun _ h => by omega⟩
  obtain ⟨_, ⟨k, hk, rfl⟩, hmin⟩ := exists_least
    (P := fun a => ∃ l, Repeated w n p l ∧ n - l = a) ⟨n - 0, 0, zero, rfl⟩
  refine ⟨k, hk, ?_⟩
  intro l hl
  have := hmin (n - l) ⟨l, hl, rfl⟩
  obtain ⟨s, _, _, hs, _⟩ := hl
  omega

/-- A witness persists to the right once its comparison window reaches the end. -/
theorem Local.later (hl : Local w n i d) (hr : n ≤ i + d) (hij : i ≤ j) :
    Local w n j d :=
  ⟨hl.1, fun t hlo _ ht => hl.2 t (by omega) (by omega) ht⟩

theorem Repeated.not_critical (h : Repeated w n p k) (hi : i ≤ k) :
    ¬ Critical w n p i := by
  obtain ⟨s, hs, hsp, _, eq⟩ := h
  intro hc
  have hlocal : Local w n i s := ⟨hs, fun t _ ht _ => eq t (by omega)⟩
  exact Nat.not_lt_of_ge (hc.2.2 s hlocal) hsp

theorem period_one (hp : Least (Period w n) 1) : Least (Critical w n 1) 0 :=
  ⟨⟨Nat.zero_le _, hp.1.localAt 0, fun _ he => he.1⟩, fun _ _ => Nat.zero_le _⟩

def ExternalAt (w : Nat → α) (n i : Nat) : Prop :=
  i ≤ n ∧ ∃ d, Least (Local w n i) d ∧ (i < d ∨ n < i + d)

/-- Before the answer, a minimum local period after `k` has room on both
sides. In fact neither end of its comparison window can touch an endpoint. -/
theorem internal_before (hp : Least (Period w n) p) (hk : LongestRepeat w n p k)
    (hc : Least (Critical w n p) c) (hki : k < i) (hic : i < c)
    (hd : Least (Local w n i) d) : d < i ∧ i + d < n := by
  have hcn := hc.1.1
  have hdp : d < p := by
    have hle := hd.2 p (hp.1.localAt i)
    apply Nat.lt_of_le_of_ne hle
    intro e
    subst d
    exact Nat.not_le_of_gt hic (hc.2 i ⟨by omega, hd⟩)
  -- A witness reaching the right boundary would persist at c.
  have hr : i + d < n := by
    apply Nat.lt_of_not_ge
    intro h
    have := hc.1.2.2 d (hd.1.later h (Nat.le_of_lt hic))
    omega
  refine ⟨?_, hr⟩
  -- A witness reaching the left boundary repeats a prefix longer than k.
  apply Nat.lt_of_not_ge
  intro h
  have rep : Repeated w n p i :=
    ⟨d, hd.1.1, hdp, by omega, fun t ht => hd.1.2 t (by omega) ht (by omega)⟩
  exact Nat.not_le_of_gt hki (hk.2 i rep)

/-- Leftmost-cut characterization (Kosolobov's Lemma 4). A longest repeat
already supplies a positive shift smaller than `p`, so `1 < p` is implicit. -/
theorem leftmost_characterization (hp : Least (Period w n) p)
    (hk : LongestRepeat w n p k) (hc : Least (Critical w n p) c) :
    k < c ∧ c < p ∧
    (∀ i d, k < i → i < c → Least (Local w n i) d → d ≤ i ∧ i + d ≤ n) ∧
    Least (fun i => k < i ∧ ExternalAt w n i) c := by
  have hkc := Nat.lt_of_not_ge (fun h => hk.1.not_critical h hc.1)
  obtain ⟨j, hj, hj'⟩ := exists_early_critical hp
  have hcp := Nat.lt_of_le_of_lt (hc.2 j hj') hj
  refine ⟨hkc, hcp, ?_, ⟨hkc, hc.1.1, p, hc.1.2, .inl hcp⟩, ?_⟩
  · intro i d hki hic hd
    have := internal_before hp hk hc hki hic hd
    omega
  · rintro i ⟨hki, _, d, hd, he⟩
    apply Nat.le_of_not_gt
    intro hic
    have := internal_before hp hk hc hki hic hd
    omega

/-- All parameters exist for every nonempty word, including the unary case. -/
theorem leftmost (w : Nat → α) (hn : 0 < n) :
    ∃ p c, Least (Period w n) p ∧ Least (Critical w n p) c ∧
      ((p = 1 ∧ c = 0) ∨ (1 < p ∧ ∃ k, LongestRepeat w n p k ∧ k < c ∧ c < p ∧
        Least (fun i => k < i ∧ ExternalAt w n i) c)) := by
  obtain ⟨p, hp⟩ := exists_period w hn
  by_cases h : p = 1
  · subst p
    exact ⟨1, 0, hp, period_one hp, .inl ⟨rfl, rfl⟩⟩
  have hp1 : 1 < p := by
    have := hp.1.1
    omega
  obtain ⟨c, hc⟩ := exists_leftmost hp
  obtain ⟨k, hk⟩ := exists_longestRepeat hp hp1
  obtain ⟨hkc, hcp, _, he⟩ := leftmost_characterization hp hk hc
  exact ⟨p, c, hp, hc, .inr ⟨hp1, k, hk, hkc, hcp, he⟩⟩

#print axioms exists_early_critical
#print axioms leftmost_characterization
#print axioms leftmost

end Leftmost

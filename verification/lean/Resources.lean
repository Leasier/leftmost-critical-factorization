import Amortized
import Geometry
import Packing

/-!
# Work accounting for the threshold scan

The work units below separate the costs of local-period queries and candidate
lists (charged by their input scales) from extension comparisons, pending-slot
inspections and spatial grid updates. The bounds concern these abstract work
units, independently of an implementation of a matching stream.
-/

namespace Leftmost.Amortized

universe u

/-- Lemma 8.1. For equal weights the mismatch at the first endpoint would
lie in the second square. For unequal weights the gap lemma rules out the
common scale. The lower edge `s` of the band need not be a power of two. -/
theorem dyadic_spacing {α : Type u} {w : Nat → α} {n x d H y e G s : Nat}
    (hx : Event w n x d H) (hy : Event w n y e G) (hxy : H < y)
    (hsd : s ≤ d) (hds : d < 2*s) (hse : s ≤ e) (hes : e < 2*s) :
    x+s ≤ y := by
  apply Nat.le_of_not_gt
  intro close
  have start := hx.start
  have stop := hx.stop
  by_cases he : e = d
  · subst e
    exact hx.mismatch (hy.least.1.2 H (by omega) hxy stop)
  have := gap hx.least hx.left (by omega) hy.least (by omega) (by omega) (by omega) he
  omega

/-! ## Grid changes on a monotone scan -/

/-- The update loop checks scales from smallest to largest and stops at
the first unchanged cell or after `m` scales. Counts changed scales only. -/
def changes (x y : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => if x = y then 0 else 1 + changes (x/2) (y/2) m

/-- Every higher cell also stays fixed once the quotients agree. -/
theorem same_cell {x y j k : Nat} (he : x / 2^j = y / 2^j) (h : j ≤ k) :
    x / 2^k = y / 2^k := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, he]

/-- The updated scales are precisely the initial segment counted by `changes`. -/
theorem changed_iff (x y m j : Nat) :
    j < changes x y m ↔ j < m ∧ x / 2^j ≠ y / 2^j := by
  induction m generalizing x y j with
  | zero => simp [changes]
  | succ m ih =>
    rw [changes]
    split
    · next h => simp [h]
    · next h =>
      cases j with
      | zero => simp [h]; omega
      | succ j =>
        rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        have := ih (x/2) (y/2) j
        omega

theorem unchanged_band {b x y m : Nat} (lo : 8 * changes x y m ≤ b) (hi : b < 8*m) :
    x / bandScale b = y / bandScale b := by
  apply Classical.byContradiction
  intro h
  have := (changed_iff x y m (b/8)).mpr ⟨by omega, h⟩
  omega

theorem changes_le_scales (x y m : Nat) : changes x y m ≤ m := by
  apply Nat.le_of_not_gt
  intro lt
  have := (changed_iff x y m m).mp lt
  omega

/-- Sum of spatial grid coordinates over the first `m` scales. -/
def potential (x : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => x + potential (x/2) m

theorem potential_le (x m : Nat) : potential x m ≤ 2*x := by
  induction m generalizing x with
  | zero => simp [potential]
  | succ m ih =>
    rw [potential]
    have := ih (x/2)
    omega

theorem changes_le {x y : Nat} (h : x ≤ y) (m : Nat) :
    changes x y m + potential x m ≤ potential y m := by
  induction m generalizing x y with
  | zero => simp [changes, potential]
  | succ m ih =>
    rw [changes, potential, potential]
    split
    · next e => subst y; omega
    · have := ih (x := x/2) (y := y/2) (by omega)
      omega

/-- Extend the successor pointer to skipped positions by setting `next i = i`.
Only actual advances contribute to pointer-distance and grid charges. -/
structure Moves (next : Nat → Nat) (r : Nat) : Prop where
  bounds : ∀ i, i < r → i ≤ next i ∧ next i ≤ r
  skipped : ∀ i j, i < r → i < j → j < next i → next j = j

variable {next : Nat → Nat} {r : Nat}

/-- Potential telescoping with holes. Any fixed point must have zero
charge, so the skipped positions can be included in the sum. -/
theorem Moves.telescope (mv : Moves next r) (f pay : Nat → Nat)
    (mono : ∀ x y, x ≤ y → f x ≤ f y)
    (step : ∀ x, x < r → pay x + f x ≤ f (next x)) :
    total pay r ≤ f r := by
  have lemma1 (u : Nat) (hu : u ≤ r) (avoid : ∀ i, i < u → next i ≤ u) :
      total pay u ≤ f u := by
    induction u using Nat.strongRecOn with
    | ind u ih =>
      by_cases hu0 : u = 0
      · subst u
        simp [total]
      have exists_last : ∃ i, i < u ∧ (i+1 = u ∨ next i = u) ∧
          (∀ j, j < i → next j ≤ i) := by
        by_cases h : ∃ i, i < u ∧ next i = u
        · obtain ⟨i, hi, hnext⟩ := h
          refine ⟨i, hi, .inr hnext, ?_⟩
          intro j hj
          apply Nat.le_of_not_gt
          intro he
          have := mv.skipped j i (by omega) hj he
          omega
        · refine ⟨u-1, by omega, .inl (by omega), ?_⟩
          intro j hj
          have := avoid j (by omega)
          have hn : next j ≠ u := fun e => h ⟨j, by omega, e⟩
          omega
      obtain ⟨i, hi, hl, clean⟩ := exists_last
      have prev := ih i hi (by omega) clean
      have rest (j : Nat) (hj : i < j) (hj' : j ≤ u) : total pay j = total pay (i+1) := by
        induction j with
        | zero => omega
        | succ j ih' =>
          by_cases he : j = i
          · rw [he]
          have skipped := mv.skipped i j (by omega) (by omega) (by omega)
          have zero := step j (by omega)
          rw [skipped] at zero
          rw [total, ih' (by omega) (by omega)]
          omega
      have atI := step i (by omega)
      have endI := mono _ _ (avoid i hi)
      rw [rest u hi (Nat.le_refl _), total]
      omega
  exact lemma1 r (Nat.le_refl _) (fun i h => (mv.bounds i h).2)

/-- At most `2r` target-grid scale updates over the entire scan, uniformly
in the number of allocated scales. -/
theorem Moves.grid (mv : Moves next r) (m : Nat) :
    total (fun i => changes i (next i) m) r ≤ 2*r := by
  apply Nat.le_trans _ (potential_le r m)
  apply mv.telescope (fun x => potential x m)
  · intro x y h
    have := changes_le h m
    omega
  · intro i hi
    exact changes_le (mv.bounds i hi).1 m

theorem Moves.distance (mv : Moves next r) :
    total (fun i => next i - i) r ≤ r := by
  apply mv.telescope (fun x => x)
  · exact fun _ _ h => h
  · intro i hi
    have := (mv.bounds i hi).1
    omega

/-! ## Per-step and complete scan charges -/

private theorem band_chunk {m : Nat} (h : m ≤ 8) (j : Nat) :
    total bandScale (8*j + m) = total bandScale (8*j) + m * 2^j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, total, ih (by omega), Nat.succ_mul m, Nat.add_assoc]
    unfold bandScale
    rw [show (8*j + m)/8 = j by omega]

theorem band_sum (j : Nat) : total bandScale (8*j) + 8 = 8 * 2^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.mul_succ, band_chunk (Nat.le_refl 8), Nat.pow_succ', Nat.mul_left_comm 8 2]
    omega

/-- Even decoding every inspected pending slot at each iteration costs
linear work in its local period. This also handles multiple simultaneous
thresholds without a separate accounting for the lives of pending records. -/
theorem pending_span {d : Nat} (hd : 0 < d) :
    total bandScale (bucket d + 1) ≤ 16*d := by
  have := total_mono bandScale (show bucket d + 1 ≤ 8 * (d.log2+1) from bucket_lt hd)
  have exactSum := band_sum (d.log2 + 1)
  rw [Nat.pow_succ'] at exactSum
  have scl : 2^d.log2 ≤ d := scale_le hd
  omega

theorem bucket_count {d : Nat} (hd : 0 < d) : bucket d + 1 ≤ 8*d := by
  have loglt : d.log2 < d := (Nat.log2_lt (by omega : d ≠ 0)).mpr
    (Nat.lt_pow_self (by decide))
  have := bucket_lt hd
  omega

/-- Abstract work units of one iteration, including a possible failed
comparison, a terminating grid test and the unconditional loop overhead.
The three additional scale-`d` charges cover current target lookup, ranking
the new pending endpoint, and creating a translated target of weight ≤ `d`.
Each inspected pending slot can pay for its own candidate reconstruction.
The complete prefix up to the maximum of the two loop limits is rewritten. -/
def stepUnits (d advance moved : Nat) :=
  d + advance + (bucket d + 1) + total bandScale (bucket d + 1) +
    3*d + max (bucket d + 1) (8*moved) + moved + 4

theorem stepUnits_le {d : Nat} (hd : 0 < d) (advance moved : Nat) :
    stepUnits d advance moved ≤ 40*d + advance + 9*moved := by
  have := pending_span hd
  have := bucket_count hd
  unfold stepUnits
  omega

/-- Every iteration is charged to its cut. A unit step and even a skipped
cut are assigned weight one here, which can only enlarge the bound. -/
def scanUnits (w next : Nat → Nat) (r m : Nat) :=
  total (fun i => stepUnits (max 1 (w i)) (next i - i) (changes i (next i) m)) r

variable {w N : Nat → Nat} {p n m : Nat}

private theorem scan_prefix_le (w next : Nat → Nat) (r m : Nat) :
    scanUnits w next r m ≤ 40 * (total w r + r) +
      total (fun i => next i - i) r + 9 * total (fun i => changes i (next i) m) r := by
  unfold scanUnits
  induction r with
  | zero => simp [total]
  | succ i ih =>
    have := stepUnits_le (d := max 1 (w i)) (by omega) (next i - i) (changes i (next i) m)
    simp only [total]
    omega

theorem Trace.work_le (tr : Trace w N r) (mv : Moves next r)
    (hp : ∀ i, i < r → w i ≤ p) (m : Nat) :
    scanUnits w next r m ≤ 2560*p + 59*r := by
  have scan := scan_prefix_le w next r m
  have grid := mv.grid m
  have walk := mv.distance
  have events := tr.linear hp
  omega

/-- Two preprocessing calls, initialization of the slots, the scan,
one final local-period query, and a unit for the final return. -/
def fullUnits (w next : Nat → Nat) (n p r : Nat) :=
  2*n + capacity p + scanUnits w next r (p.log2+1) + p + 1

theorem Trace.fullUnits_le (tr : Trace w N r) (mv : Moves next r)
    (hp : ∀ i, i < r → w i ≤ p) (hpr : r ≤ p) (hpn : p ≤ n) (hpos : 0 < p) :
    fullUnits w next n p r ≤ 2631*n := by
  have scan := tr.work_le mv hp (p.log2+1)
  have loglt := (Nat.log2_lt (by omega : p ≠ 0)).mpr
    (Nat.lt_pow_self (a := 2) (n := p) (by decide))
  unfold fullUnits capacity
  omega

/-- Composition rule for any constant conversion factor from work units
to primitive steps, with no constraint on how the work is distributed
among cuts. -/
theorem Trace.linear_cost (tr : Trace w N r) (mv : Moves next r)
    (hp : ∀ i, i < r → w i ≤ p) (hpr : r ≤ p) (hpn : p ≤ n) (hpos : 0 < p)
    {cost factor : Nat} (hc : cost ≤ factor * fullUnits w next n p r) :
    cost ≤ (factor * 2631) * n := by
  rw [Nat.mul_assoc]
  exact Nat.le_trans hc (Nat.mul_le_mul_left _ (tr.fullUnits_le mv hp hpr hpn hpos))

end Leftmost.Amortized

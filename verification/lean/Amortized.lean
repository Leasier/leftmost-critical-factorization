/-!
# Linear bound for the sum of scan weights

Put the weight of an evaluated non-unit internal event at its cut and zero
elsewhere. The excluded right endpoint `r` is the critical cut. We split a
segment at a maximum weight. This yields the same contraction as the chain
of thresholds in the paper, without needing an explicit list of chain heads.
-/

namespace Leftmost.Amortized

/-- Sum over `[0,r)`. -/
def total (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => total w i + w i

/-- Two evaluated non-unit events in the band `[s,2s)` are at least `s` apart. -/
def Spaced (w : Nat → Nat) (r : Nat) : Prop :=
  ∀ x y s, x < y → y < r → s ≤ w x → w x < 2*s → s ≤ w y → w y < 2*s → x+s ≤ y

/-- The local scan properties used in the amortization. The last alternative
in `reuse` captures the common threshold and the short residual interval
after a quantized target hit. No bound on sums or recurrence is assumed. -/
structure Trace (w N : Nat → Nat) (r : Nat) : Prop where
  later : ∀ x, x < r → 0 < w x → x < N x
  double : ∀ x, 0 < w x → x < r → N x < r → 2*w x ≤ w (N x)
  small : ∀ x y, 0 < w x → x < y → y < N x → y < r → 2*w y < w x
  reuse : ∀ x y, 0 < w x → x < r → 3*w (N x) < 7*w x → N x < y → y < N (N x) → y < r →
    3*w y < 2*w x ∨ (w y = w x ∧ N y = N (N x) ∧
      ∀ z, y < z → z < N y → z < r → 0 < w z → N y < z + max 1 (w x / 1024))
  spaced : Spaced w r

variable {w N : Nat → Nat} {l u r q b : Nat}

theorem total_mono (w : Nat → Nat) (h : l ≤ u) : total w l ≤ total w u := by
  induction u with
  | zero => rw [show l = 0 by omega]; exact Nat.le_refl _
  | succ u ih =>
    by_cases he : l = u + 1
    · exact he ▸ Nat.le_refl _
    rw [total]
    exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

private theorem total_eq (h : l ≤ u) (hz : ∀ i, l ≤ i → i < u → w i = 0) :
    total w u = total w l := by
  induction u with
  | zero => rw [show l = 0 by omega]
  | succ u ih =>
    by_cases he : l = u + 1
    · rw [he]
    rw [total, hz u (by omega) (by omega), Nat.add_zero]
    exact ih (by omega) (fun i hi hi' => hz i hi (by omega))

private theorem maximum (w : Nat → Nat) (h : l < u) :
    ∃ i, l ≤ i ∧ i < u ∧ ∀ j, l ≤ j → j < u → w j ≤ w i := by
  induction u with
  | zero => omega
  | succ u ih =>
    by_cases hl : l = u
    · exact ⟨u, by omega, by omega, fun j hj hj' => by
        rw [show j = u by omega]
        exact Nat.le_refl _⟩
    obtain ⟨i, hi, hi', hmax⟩ := ih (by omega)
    by_cases hw : w i ≤ w u
    · refine ⟨u, by omega, by omega, ?_⟩
      intro j hj hj'
      by_cases hu : j = u
      · rw [hu]
        exact Nat.le_refl _
      exact Nat.le_trans (hmax j hj (by omega)) hw
    · refine ⟨i, hi, by omega, ?_⟩
      intro j hj hj'
      by_cases hu : j = u
      · rw [hu]
        omega
      exact hmax j hj (by omega)

/-- Number of events of weight at least `b` before cut `u`. -/
def count (w : Nat → Nat) (b u : Nat) : Nat :=
  total (fun i => if b ≤ w i then 1 else 0) u

private theorem count_step (w : Nat → Nat) (b u : Nat) :
    count w b (u+1) = count w b u + if b ≤ w u then 1 else 0 := rfl

private theorem count_mono (w : Nat → Nat) (b : Nat) (h : l ≤ u) :
    count w b l ≤ count w b u :=
  total_mono (fun i => if b ≤ w i then 1 else 0) h

private theorem count_same (h : l ≤ u)
    (hgap : ∀ i, l ≤ i → i < u → b ≤ w i → 2*b ≤ w i) :
    count w b u + count w (2*b) l = count w b l + count w (2*b) u := by
  induction u with
  | zero => rw [show l = 0 by omega]
  | succ u ih =>
    by_cases he : l = u + 1
    · rw [he]
    have eq := ih (by omega) (fun i hi hi' => hgap i hi (by omega))
    have q := hgap u (by omega) (by omega)
    rw [count_step w b u, count_step w (2*b) u]
    split <;> split <;> omega

/-- In an interval of width at most `b`, there is at most one weight in
`[b,2b)`. This works for any integral `b`. -/
private theorem one_band (hs : Spaced w r) (h : l ≤ u) (hu : u ≤ r) (hw : u ≤ l+b) :
    count w b u + count w (2*b) l ≤ count w b l + count w (2*b) u + 1 := by
  by_cases hit : ∃ i, l ≤ i ∧ i < u ∧ b ≤ w i ∧ w i < 2*b
  · obtain ⟨i, hi, hi', hb, hb'⟩ := hit
    have left : count w b i + count w (2*b) l = count w b l + count w (2*b) i := by
      apply count_same hi
      intro j hj hj' hbj
      apply Nat.le_of_not_gt
      intro hbj'
      have := hs j i b hj' (by omega) hbj hbj' hb hb'
      omega
    have right : count w b u + count w (2*b) (i+1) =
        count w b (i+1) + count w (2*b) u := by
      apply count_same hi'
      intro j hj hj' hbj
      apply Nat.le_of_not_gt
      intro hbj'
      have := hs i j b hj (by omega) hb hb' hbj hbj'
      omega
    rw [count_step w (2*b) i, count_step w b i] at right
    split at right <;> omega
  · have eq := count_same (w := w) (b := b) h (fun i hi hi' hb =>
      Nat.le_of_not_gt (fun hb' => hit ⟨i, hi, hi', hb, hb'⟩))
    omega

/-- Count the occupied bands `[b,2b),[2b,4b),...` in a short tail. -/
theorem short_count (hs : Spaced w r) (h : l ≤ u) (hu : u ≤ r) (hw : u ≤ l+b)
    (k : Nat) (hbound : ∀ i, l ≤ i → i < u → w i < 2^k * b) :
    count w b u ≤ count w b l + k := by
  induction k generalizing b with
  | zero =>
    have eq : count w b u = count w b l := by
      apply total_eq h
      intro i hi hi'
      have hbi := hbound i hi hi'
      rw [Nat.pow_zero, Nat.one_mul] at hbi
      change (if b ≤ w i then 1 else 0) = 0
      split <;> omega
    omega
  | succ k ih =>
    have c := one_band hs h hu hw
    have c' := ih (b := 2*b) (by omega) (by
      intro i hi hi'
      have t := hbound i hi hi'
      rwa [Nat.pow_succ, Nat.mul_assoc] at t)
    omega

/-- The induction property for a weight cap `q` and any contiguous
segment of the trace. -/
def Budget (w : Nat → Nat) (r q : Nat) : Prop :=
  ∀ l u, l ≤ u → u ≤ r → (∀ i, l ≤ i → i < u → w i ≤ q) →
    total w u ≤ total w l + 64*q

/-- Each event at or above the cutoff breaks the segment in two. The other
events form at most one more segment than the number of such events. -/
private theorem split_by_large (seg : Budget w r b) (h : l ≤ u) (hu : u ≤ r)
    (hw : ∀ i, l ≤ i → i < u → w i ≤ q) :
    total w u ≤ total w l + 64*b + (q + 64*b) * (count w b u - count w b l) := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases large : ∃ i, l ≤ i ∧ i < u ∧ b ≤ w i
    · obtain ⟨j, hj, hj', hjb⟩ := large
      -- Split off the last large event and the suffix after it.
      obtain ⟨i, hi, hi', hmax⟩ :=
        maximum (fun k => if b ≤ w k then k+1 else 0) (Nat.lt_of_le_of_lt hj hj')
      have hib : b ≤ w i := by
        have := hmax j hj hj'
        by_cases hbi : b ≤ w i
        · exact hbi
        · simp [hjb, hbi] at this
      have right := seg (i+1) u hi' hu (by
        intro t ht ht'
        have := hmax t (by omega) ht'
        by_cases hbt : b ≤ w t
        · simp [hbt, hib] at this
          omega
        · omega)
      have left := ih i hi' hi (by omega) (fun t ht ht' => hw t ht (by omega))
      have before := count_mono w b hi
      have after := count_mono w b hi'
      rw [count_step] at after
      have delta : count w b i - count w b l + 1 ≤ count w b u - count w b l := by
        split at after <;> omega
      have mul := Nat.mul_le_mul_left (q + 64*b) delta
      rw [Nat.mul_add, Nat.mul_one] at mul
      rw [total] at right
      have := hw i hi hi'
      omega
    · have bound := seg l u h hu (by
        intro i hi hi'
        exact Nat.le_of_not_gt (fun hf => large ⟨i, hi, hi', by omega⟩))
      omega

/-- All events left by a target jump after `y` fit in a short interval.
Starting the bands at `b = w y / 1024` (rather than rounding `b` to a
power of two) leaves at most ten events of weight at least `b`. The direct
charge and the induction budgets of the eleven gaps total at most `11*w y`. -/
theorem Trace.residual (tr : Trace w N r) {y : Nat} (hy : y < u) (hu : u ≤ r)
    (hp : 0 < w y) (hn : u ≤ N y)
    (short : ∀ z, y < z → z < N y → z < r → 0 < w z → N y < z + max 1 (w y / 1024))
    (seg : Budget w r (w y / 1024)) :
    total w u ≤ total w (y+1) + 11*w y := by
  let b := w y / 1024
  change Budget w r b at seg
  have zero : ∀ z, y < z → z < u → z + b ≤ u → w z = 0 := by
    intro z hz hz' hzu
    by_cases h : 0 < w z
    · have e := short z hz (by omega) (by omega) h
      omega
    omega
  by_cases hb : b = 0
  · have := total_eq (w := w) (l := y+1) (u := u) hy
      (fun z hz hz' => zero z hz hz' (by omega))
    omega
  let first := max (y+1) (u-b)
  have hfirst : first ≤ u := by omega
  have prefixEq : total w first = total w (y+1) := by
    apply total_eq (by omega)
    exact fun z hz hz' => zero z hz (by omega) (by omega)
  have weight (i) (hi : first ≤ i) (hi' : i < u) : 2*w i < w y :=
    tr.small y i hp (by omega) (by omega) (by omega)
  have fewer := short_count (b := b) tr.spaced hfirst hu (by omega) 10 (by
    intro i hi hi'
    have := weight i hi hi'
    rw [show (2:Nat)^10 = 1024 by decide]
    omega)
  have splitCost := split_by_large (q := w y) seg hfirst hu (by
    intro i hi hi'
    have := weight i hi hi'
    omega)
  have charge := Nat.mul_le_mul_left (w y + 64*b)
    (show count w b u - count w b first ≤ 10 by omega)
  rw [Nat.mul_comm _ 10] at charge
  omega

/-- Before a peak, every positive weight has a threshold at or before the
peak. A weight exceeding `3/7` of the peak cannot double twice. -/
private theorem Trace.before_peak (tr : Trace w N r) {x y : Nat} (hx : l ≤ x)
    (hxy : x < y) (hy : y < u) (hu : u ≤ r)
    (peak : ∀ j, l ≤ j → j < u → w j ≤ w y) :
    2*w x ≤ w y ∧ (3*w y < 7*w x → N x = y) := by
  by_cases hp : 0 < w x
  · have nx := tr.later x (by omega) hp
    have le : N x ≤ y := by
      apply Nat.le_of_not_gt
      intro h
      have := tr.small x y hp hxy h (by omega)
      have := peak x hx (by omega)
      omega
    have doubled := tr.double x hp (by omega) (by omega)
    have nle := peak (N x) (by omega) (by omega)
    refine ⟨by omega, ?_⟩
    intro near
    by_cases stop : y < N (N x)
    · by_cases eq : N x = y
      · exact eq
      have := tr.small (N x) y (by omega) (by omega) stop (by omega)
      omega
    · have step := tr.later (N x) (by omega) (by omega)
      have second := tr.double (N x) (by omega) (by omega) (by omega)
      have := peak (N (N x)) (by omega) (by omega)
      omega
  · omega

/-- A near-doubling peak is followed by small events, possibly a single
event of the source weight, then at most a quantized residual tail. -/
private theorem Trace.near_suffix (tr : Trace w N r) {x y : Nat} (hx : x < r)
    (hy : y < u) (hu : u ≤ r) (hn : u ≤ N y) (hx' : N x = y)
    (near : 3*w y < 7*w x) (hd : 2*w x ≤ q)
    (ih : ∀ k, k < q → Budget w r k) :
    total w u ≤ total w (y+1) + 64*(2*w x / 3) + 12*w x := by
  have alternatives (i : Nat) (hi : y < i) (hi' : i < u) :
      3*w i < 2*w x ∨ (w i = w x ∧ N i = N y ∧
        ∀ z, i < z → z < N i → z < r → 0 < w z → N i < z + max 1 (w x / 1024)) := by
    simpa only [hx'] using tr.reuse x i (by omega) hx (by rw [hx']; exact near) (by omega)
      (by rw [hx']; omega) (by omega)
  have pre := ih (2*w x / 3) (by omega)
  by_cases target : ∃ z, y < z ∧ z < u ∧ w z = w x
  · obtain ⟨z, hz, hz', hzEq⟩ := target
    obtain small | ⟨_, hzN, jump⟩ := alternatives z hz hz'
    · omega
    have left := pre (y+1) z hz (by omega) (by
      intro i hi hi'
      obtain short | ⟨hEq, hN, _⟩ := alternatives i hi (by omega)
      · omega
      · have := tr.small i z (by omega) hi' (by omega) (by omega)
        omega)
    rw [← hzEq] at jump
    have right := tr.residual hz' hu (by omega) (by omega) jump
      (ih (w z / 1024) (by omega))
    rw [total] at right
    omega
  · have tail := pre (y+1) u hy hu (by
      intro i hi hi'
      obtain short | ⟨hEq, _⟩ := alternatives i hi hi'
      · omega
      · exact False.elim (target ⟨i, hi, hi', hEq⟩))
    omega

/-- The segment at a maximum `D` splits into a prefix, one head and a suffix.
In the ordinary case the prefix and suffix caps sum to at most `13D/14`.
In the near-doubling case they are at most `D/2` and `D/3`, with the extra
charge bounded by the short-tail argument above. -/
theorem Trace.budget (tr : Trace w N r) (q : Nat) : Budget w r q := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    intro l u hlu hu cap
    by_cases nonempty : l < u
    · obtain ⟨y, hy, hy', peak⟩ := maximum w nonempty
      have hD := cap y hy hy'
      by_cases hp : 0 < w y
      · have hn : u ≤ N y := by
          apply Nat.le_of_not_gt
          intro h
          have hyN := tr.later y (by omega) hp
          have hd := tr.double y hp (by omega) (by omega)
          have := peak (N y) (by omega) h
          omega
        have before (i : Nat) (hi : l ≤ i) (hi' : i < y) :=
          tr.before_peak hi hi' hy' hu peak
        by_cases source : ∃ x, l ≤ x ∧ x < y ∧ 3*w y < 7*w x
        · obtain ⟨x, hx, hx', near⟩ := source
          have ha := before x hx hx'
          have prefixBound := ih (w y / 2) (by omega) l y hy (by omega) (by
            intro i hi hi'
            have := (before i hi hi').1
            omega)
          have suffixBound := tr.near_suffix (by omega : x < r) hy' hu hn
            (ha.2 near) near (by omega) ih
          rw [total] at suffixBound
          omega
        · have prefixBound := ih (3*w y / 7) (by omega) l y hy (by omega) (by
            intro i hi hi'
            have h : 7*w i ≤ 3*w y :=
              Nat.le_of_not_gt (fun h' => source ⟨i, hi, hi', h'⟩)
            omega)
          have suffixBound := ih (w y / 2) (by omega) (y+1) u hy' hu (by
            intro i hi hi'
            have := tr.small y i hp hi (by omega) (by omega)
            omega)
          rw [total] at suffixBound
          omega
      · have := total_eq (w := w) hlu (by
          intro i hi hi'
          have := peak i hi hi'
          omega)
        omega
    · have : l = u := by omega
      rw [this]
      omega

/-- In particular, the whole trace has total weight at most `64*p`. -/
theorem Trace.linear (tr : Trace w N r) {p : Nat} (hp : ∀ i, i < r → w i ≤ p) :
    total w r ≤ 64*p := by
  have := tr.budget p 0 r (Nat.zero_le _) (Nat.le_refl _) (fun i _ => hp i)
  rwa [total, Nat.zero_add] at this

#print axioms Trace.linear

end Leftmost.Amortized

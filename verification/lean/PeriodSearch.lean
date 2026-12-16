import Probe

/-!
# Two-stream comparison and minimum global period (Appendix A)

The two sorted matching streams are each compressed into three indices
by the short-window lemma. This permits scanning the common offsets in
either direction without storing or reversing a list of hits.
-/

namespace Leftmost.PrimitiveOps

open Window

universe u
variable {α : Type u} {w : Nat → α} {n e b L H d p : Nat}

/-- At scale `L` the first and last pieces jointly cover the factor. -/
theorem two_pieces (hd : L ≤ d) (h2 : d < 2 * L) (he : d ≤ e) :
    Same w (e - d) b d ↔ Same w b (e - d) L ∧ Same w (e - L) (b + (d - L)) L := by
  constructor
  · intro h
    refine ⟨fun i hi => (h i (by omega)).symm, ?_⟩
    intro i hi
    have eq := h (d - L + i) (by omega)
    rwa [show e - d + (d - L + i) = e - L + i by omega,
         ← Nat.add_assoc b (d - L) i] at eq
  · rintro ⟨a, z⟩
    intro i hi
    by_cases h : i < L
    · exact (a i h).symm
    have eq := z (i - (d - L)) (by omega)
    rwa [show e - L + (i - (d - L)) = e - d + i by omega,
         show b + (d - L) + (i - (d - L)) = b + i by omega] at eq

variable [DecidableEq α]

/-- Query the first stream in reverse order by reflecting its *indices*.
The returned predicate must only be used on `[L,H]`. -/
def twoStream (w : Nat → α) (e b L H : Nat) : Timed (Nat → Bool) :=
  if L ≤ H then
    let a := probe w b L (e - H) (e - L + 1)
    let z := probe w (e - L) L b (b + (H - L) + 1)
    ⟨fun d => contains a.value (e - d) && contains z.value (b + (d - L)),
      a.work + z.work + 1⟩
  else ⟨fun _ => false, 1⟩

theorem twoStream_spec (he : H ≤ e) (h2 : H < 2 * L) (hd : L ≤ d) (hd' : d ≤ H) :
    (twoStream w e b L H).value d = true ↔ Same w (e - d) b d := by
  unfold twoStream
  rw [ite_eq_left (by omega : L ≤ H)]
  dsimp only
  rw [Bool.and_eq_true, contains_spec (probe_spec ..) (by omega),
      contains_spec (probe_spec ..) (by omega), two_pieces hd (by omega) (by omega)]
  unfold Hit
  exact ⟨fun h => ⟨h.1.2.2, h.2.2.2⟩, fun h =>
    ⟨⟨by omega, by omega, h.1⟩, ⟨by omega, by omega, h.2⟩⟩⟩

theorem twoStream_work (w : Nat → α) (e b : Nat) (h2 : H < 2 * L) :
    (twoStream w e b L H).work ≤ 9 * L := by
  have := probe_work w b L (e - H) (e - L + 1)
  have := probe_work w (e - L) L b (b + (H - L) + 1)
  unfold twoStream
  split <;> dsimp only <;> omega

/-- Maximum in the closed interval, using zero for a missed search. -/
def MaxIn (P : Nat → Prop) (L H z : Nat) : Prop :=
  (z = 0 ∨ (L ≤ z ∧ z ≤ H ∧ P z)) ∧ ∀ d, L ≤ d → d ≤ H → P d → d ≤ z

private def largest (f : Nat → Bool) (L H : Nat) : Nat :=
  let m := H + 1 - L
  let j := seek (fun i => f (H - i) = true) 0 m
  if j < m then H - j else 0

private theorem largest_spec (f : Nat → Bool) (P : Nat → Prop)
    (ok : ∀ d, L ≤ d → d ≤ H → (f d = true ↔ P d)) :
    MaxIn P L H (largest f L H) := by
  let m := H + 1 - L
  let j := seek (fun i => f (H - i) = true) 0 m
  have hj := seek_spec (fun i => f (H - i) = true) 0 m
  have prev (d : Nat) (hl : L ≤ d) (hr : d ≤ H) (hit : P d) : j ≤ H - d := by
    apply seek_le _ _ (Nat.zero_le _)
    rw [show H - (H - d) = d by omega]
    exact (ok d hl hr).mpr hit
  change MaxIn _ _ _ (if j < m then H - j else 0)
  split
  · rename_i h
    have e : f (H - j) = true := hj.2.2.1 (by omega)
    refine ⟨.inr ⟨by omega, by omega, (ok _ (by omega) (by omega)).mp e⟩, ?_⟩
    intro d hl hr hd
    have := prev d hl hr hd
    omega
  · refine ⟨.inl rfl, ?_⟩
    intro d hl hr hd
    have := prev d hl hr hd
    omega

/-- The largest border reported at one dyadic scale. -/
def borderStep (w : Nat → α) (n L H : Nat) : Timed Nat :=
  let s := twoStream w n 0 L H
  ⟨largest s.value L H, s.work + (H + 1 - L)⟩

private theorem borderStep_spec (w : Nat → α) (hn : H ≤ n) (h2 : H < 2 * L) :
    MaxIn (fun d => Same w (n - d) 0 d) L H (borderStep w n L H).value :=
  largest_spec _ _ (fun _ l r => twoStream_spec hn h2 l r)

private theorem borderStep_work (w : Nat → α) (n : Nat) (h2 : H < 2 * L) :
    (borderStep w n L H).work ≤ 10 * L := by
  have := twoStream_work w n 0 h2
  unfold borderStep
  dsimp only
  omega

/-- Both local registers returned by the body of the period loop. -/
theorem borderStep_bounds (w : Nat → α) (hn : H ≤ n) (h2 : H < 2 * L) :
    (borderStep w n L H).value ≤ H ∧ (borderStep w n L H).work ≤ 10 * L := by
  refine ⟨?_, borderStep_work w n h2⟩
  rcases (borderStep_spec w hn h2).1 with equal | ⟨_, hi, _⟩
  · omega
  · exact hi

/-- `fuel` is a termination counter. The algorithm carries only the scale,
best border, and charge in addition to the two matching summaries. -/
def periodLoop (w : Nat → α) (n : Nat) : Nat → Nat → Nat → Nat → Timed Nat
  | 0, _, best, cost => ⟨n - best, cost⟩
  | fuel + 1, L, best, cost =>
    if L < n then
      let s := borderStep w n L (min (2 * L - 1) (n - 1))
      periodLoop w n fuel (2 * L) (max best s.value) (cost + s.work + 1)
    else ⟨n - best, cost⟩

omit [DecidableEq α] in
private theorem combine {P : Nat → Prop} {u v : Nat}
    (h₀ : MaxIn P 1 (L - 1) u) (h₁ : MaxIn P L H v) (hl : 0 < L) (hh : L ≤ H) :
    MaxIn P 1 H (max u v) := by
  constructor
  · rcases Nat.le_total u v with le | le
    · rw [Nat.max_eq_right le]
      rcases h₁.1 with e | ⟨a, b, c⟩
      · exact .inl e
      · exact .inr ⟨by omega, b, c⟩
    · rw [Nat.max_eq_left le]
      rcases h₀.1 with e | ⟨a, b, c⟩
      · exact .inl e
      · exact .inr ⟨a, by omega, c⟩
  · intro i il ir hi
    by_cases h : i < L
    · exact Nat.le_trans (h₀.2 i il (by omega) hi) (Nat.le_max_left _ _)
    · exact Nat.le_trans (h₁.2 i (by omega) ir hi) (Nat.le_max_right _ _)

omit [DecidableEq α] in
theorem period_border (hd : 0 < d) (hdn : d ≤ n) :
    Period w n d ↔ Same w (n - (n - d)) 0 (n - d) := by
  rw [show n - (n - d) = d by omega]
  constructor
  · intro h i hi
    rw [Nat.zero_add, Nat.add_comm d i]
    exact (h.2.2 i (by omega)).symm
  · intro h
    refine ⟨hd, hdn, ?_⟩
    intro i hi
    have e := h i (by omega)
    rw [Nat.zero_add, Nat.add_comm d i] at e
    exact e.symm

omit [DecidableEq α] in
private theorem period_of_max {z : Nat} (hn : 0 < n)
    (hm : MaxIn (fun i => Same w (n - i) 0 i) 1 (n - 1) z) :
    Least (Period w n) (n - z) := by
  constructor
  · rcases hm.1 with e | ⟨_, hi, h⟩
    · exact ⟨by omega, by omega, fun i hi => by omega⟩
    apply (period_border (by omega) (by omega)).mpr
    rwa [show n - (n - z) = z by omega]
  · intro d hd
    have hdn := hd.2.1
    by_cases eq : d = n
    · omega
    have pos := hd.1
    have := hm.2 (n - d) (by omega) (by omega) ((period_border pos hdn).mp hd)
    omega

private theorem periodLoop_spec (w : Nat → α) {fuel best cost : Nat} (hn : 0 < n)
    (hl : 0 < L) (hclock : n ≤ fuel + L) (hb : L ≤ 2 * n)
    (hmax : MaxIn (fun i => Same w (n - i) 0 i) 1 (min (L - 1) (n - 1)) best) :
    Least (Period w n) (periodLoop w n fuel L best cost).value ∧
    (periodLoop w n fuel L best cost).work + 11 * L ≤ cost + 22 * n := by
  induction fuel generalizing L best cost with
  | zero =>
    rw [Nat.min_eq_right (by omega : n - 1 ≤ L - 1)] at hmax
    exact ⟨period_of_max hn hmax, show cost + 11 * L ≤ _ by omega⟩
  | succ f ih =>
    rw [periodLoop]
    split
    · rename_i h
      let H := min (2 * L - 1) (n - 1)
      have h2 : H < 2 * L := by omega
      have step := borderStep_spec w (by omega : H ≤ n) h2
      have charge := borderStep_work w n h2
      rw [Nat.min_eq_left (by omega : L - 1 ≤ n - 1)] at hmax
      have next := combine hmax step hl (by omega)
      have recu := ih (L := 2 * L) (cost := cost + (borderStep w n L H).work + 1)
        (by omega) (by omega) (by omega) next
      refine ⟨recu.1, ?_⟩
      unfold H at charge recu
      dsimp only
      omega
    · rw [Nat.min_eq_right (by omega : n - 1 ≤ L - 1)] at hmax
      exact ⟨period_of_max hn hmax, show cost + 11 * L ≤ _ by omega⟩

def period (w : Nat → α) (n : Nat) : Timed Nat := periodLoop w n n 1 0 0

private theorem period_result (w : Nat → α) (hn : 0 < n) :
    Least (Period w n) (period w n).value ∧ (period w n).work ≤ 22 * n := by
  have h := periodLoop_spec w (fuel := n) (L := 1) (best := 0) (cost := 0)
    hn (by decide) (by omega) (by omega) ⟨.inl rfl, fun _ hl hr _ => by omega⟩
  unfold period
  exact ⟨h.1, by omega⟩

theorem period_spec (w : Nat → α) (hn : 0 < n) :
    Least (Period w n) (period w n).value := (period_result w hn).1

theorem period_work (w : Nat → α) (hn : 0 < n) : (period w n).work ≤ 22 * n :=
  (period_result w hn).2

theorem period_eq (w : Nat → α) (hn : 0 < n) :
    (period w n).value = globalPeriod w n :=
  (period_spec w hn).unique (globalPeriod_spec w hn)

end Leftmost.PrimitiveOps

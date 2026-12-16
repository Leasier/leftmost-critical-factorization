import CallSpace

/-!
# Live registers during preprocessing and local queries

The predicates follow the executed branches of `periodLoop`, `prefixLoop`
and `localLoop`. Each describes a tail call by the same fixed register
layout, including the remaining fuel and the work accumulator. The final
argument is the actual result of the loop. No list of earlier states is
part of the executable algorithms.

A word has `n.log2 + 1` bits. Ordinary indices fit in one word. A scale
that just doubled, a pointer that passed the end, or the sentinel `n+1`
can use two. Seven words suffice for each work accumulator.
-/

namespace Leftmost.TimedScan

open PrimitiveOps

universe u
variable {α : Type u} [DecidableEq α] {w : Nat → α}
variable {n p c fuel L a best cost : Nat}

/-! ## Minimum global period -/

def BorderFrame (n fuel L best cost : Nat) : Prop :=
  Fits n 1 fuel ∧ Fits n 2 L ∧ Fits n 1 best ∧ Fits n 7 cost

def BorderFrames (w : Nat → α) (n : Nat) :
    Nat → Nat → Nat → Nat → Timed Nat → Prop
  | 0, L, best, cost, out =>
    BorderFrame n 0 L best cost ∧ n ≤ L ∧ out = ⟨n - best, cost⟩
  | fuel + 1, L, best, cost, out =>
    BorderFrame n (fuel + 1) L best cost ∧
    if L < n then
      let H := min (2 * L - 1) (n - 1)
      let q := borderStep w n L H
      Fits n 1 H ∧ PiecesFit w n n 0 L H ∧ Fits n 1 q.value ∧ Fits n 5 q.work ∧
      BorderFrames w n fuel (2 * L) (max best q.value) (cost + q.work + 1) out
    else out = ⟨n - best, cost⟩

private theorem border_frames (w : Nat → α) (hn : 0 < n) (hf : fuel ≤ n)
    (hl : 0 < L) (cap : L ≤ 2 * n) (enough : n ≤ fuel + L)
    (bound : best ≤ n) (spent : cost + 11 ≤ 11 * L) :
    BorderFrames w n fuel L best cost (periodLoop w n fuel L best cost) := by
  have frame (f l b k : Nat) (len : f ≤ n) (scale : l ≤ 2 * n)
      (ans : b ≤ n) (acc : k ≤ 22 * n) : BorderFrame n f l b k :=
    ⟨index_fits len, scaled_fits (k := 1) scale, index_fits ans, scaled_fits (k := 6) (by omega)⟩
  induction fuel generalizing L best cost with
  | zero => exact ⟨frame _ _ _ _ hf cap bound (by omega), by omega, rfl⟩
  | succ f ih =>
    rw [BorderFrames, periodLoop]
    refine ⟨frame _ _ _ _ hf cap bound (by omega), ?_⟩
    split
    · rename_i active
      let H := min (2 * L - 1) (n - 1)
      have h2 : H < 2 * L := by omega
      have endBound : H ≤ n := by omega
      obtain ⟨value, ticks⟩ := borderStep_bounds w endBound h2
      unfold H at value ticks
      refine ⟨index_fits endBound, pieces_fit w hn (by omega) endBound (Nat.le_refl _)
        (by omega) h2, index_fits (Nat.le_trans value endBound),
        scaled_fits (k := 4) (by omega), ?_⟩
      exact ih (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rfl

theorem period_space (w : Nat → α) (hn : 0 < n) :
    BorderFrames w n n 1 0 0 (period w n) :=
  border_frames w hn (Nat.le_refl _) (by decide) (by omega) (by omega) (by omega) (by decide)

/-! ## Longest repeated prefix -/

def PrefixFrame (n fuel a L best cost : Nat) : Prop :=
  Fits n 2 fuel ∧ Fits n 2 a ∧ Fits n 1 L ∧ Fits n 1 best ∧ Fits n 7 cost

def PrefixFrames (w : Nat → α) (n p : Nat) :
    Nat → Nat → Nat → Nat → Nat → Timed Nat → Prop
  | 0, a, L, best, cost, out =>
    PrefixFrame n 0 a L best cost ∧ p ≤ a ∧ out = ⟨best, cost⟩
  | fuel + 1, a, L, best, cost, out =>
    PrefixFrame n (fuel + 1) a L best cost ∧
    if a < p then
      let b := min p (a + L)
      let q := blockMax w n a b L
      let grow := q.value = 2 * L
      Fits n 1 b ∧ Fits n 1 (min (2 * L) n) ∧
      BlockFits w n a b L ∧
      Fits n 1 q.value ∧ Fits n 5 q.work ∧
      PrefixFrames w n p fuel (if grow then a else a + L) (if grow then 2 * L else L)
        (max best q.value) (cost + q.work + 1) out
    else out = ⟨best, cost⟩

private theorem prefix_frames (w : Nat → α) (pn : p ≤ n) (hf : fuel ≤ 2 * n)
    (ha : a ≤ 2 * n) (hl : 0 < L) (cap : L ≤ n) (enough : p + n ≤ fuel + a + L)
    (bound : best ≤ n) (spent : cost ≤ 13 * (a + L)) :
    PrefixFrames w n p fuel a L best cost (prefixLoop w n p fuel a L best cost) := by
  have frame (f i l b k : Nat) (len : f ≤ 2 * n) (ptr : i ≤ 2 * n)
      (scale : l ≤ n) (ans : b ≤ n) (acc : k ≤ 39 * n) : PrefixFrame n f i l b k :=
    ⟨scaled_fits (k := 1) len, scaled_fits (k := 1) ptr, index_fits scale,
      index_fits ans, scaled_fits (k := 6) (by omega)⟩
  induction fuel generalizing a L best cost with
  | zero => exact ⟨frame _ _ _ _ _ hf ha cap bound (by omega), by omega, rfl⟩
  | succ f ih =>
    rw [PrefixFrames, prefixLoop]
    refine ⟨frame _ _ _ _ _ hf ha cap bound (by omega), ?_⟩
    split
    · rename_i active
      let b := min p (a + L)
      let q := blockMax w n a b L
      have hw : b ≤ a + L := by omega
      have val : q.value ≤ n := by
        unfold q
        rcases (blockMax_spec w cap hw).1 with zero | ⟨_, _, _, _, hi, _⟩ <;> omega
      have ticks : q.work ≤ 12 * L := blockMax_work w n hl hw
      unfold q b at val ticks
      refine ⟨index_fits (by omega), index_fits (Nat.min_le_right _ _),
        block_fits w (by omega) (by omega) cap hw, index_fits val,
        scaled_fits (k := 4) (by omega), ?_⟩
      dsimp only
      split <;> apply ih <;> omega
    · rfl

theorem longest_space (hp : Least (Period w n) p) :
    PrefixFrames w n p (p + n) 1 1 0 0 (longest w n p) := by
  have pn := hp.1.2.1
  have := hp.1.1
  exact prefix_frames w pn (by omega) (by omega) (by decide) (by omega)
    (by omega) (by omega) (by decide)

/-! ## Local period at a cut -/

def LocalFrames (w : Nat → α) (n c p : Nat) : Nat → Nat → Nat → Timed Nat → Prop
  | 0, _, _, _ => False
  | fuel + 1, L, cost, out =>
    let H := min (2 * L - 1) n
    let q := localStep w n c p L H
    let next := cost + q.work + 1
    Fits n 1 (fuel + 1) ∧ Fits n 1 L ∧ Fits n 1 H ∧ Fits n 7 cost ∧
    LocalRequests w n c L H ∧ Fits n 2 q.value ∧ Fits n 6 q.work ∧
    if q.value ≤ n then Fits n 1 q.value ∧ Fits n 7 next ∧ out = ⟨q.value, next⟩
    else LocalFrames w n c p fuel (2 * L) next out

private theorem local_frames (hp : Least (Period w n) p) (hc : c ≤ n)
    (hf : fuel ≤ n) (hl : 0 < L) (cap : L ≤ p) (enough : p < fuel + L)
    (spent : cost + 27 ≤ 27 * L) :
    LocalFrames w n c p fuel L cost (localLoop w n c p fuel L cost) := by
  have pn := hp.1.2.1
  induction fuel generalizing L cost with
  | zero => omega
  | succ f ih =>
    have h2 : min (2 * L - 1) n < 2 * L := by omega
    have upper := Nat.min_le_right (2 * L - 1) n
    obtain ⟨value, ticks, stop⟩ := localStep_bounds hp hc hl h2 upper cap
    rw [LocalFrames, localLoop]
    dsimp only
    refine ⟨index_fits hf, index_fits (by omega), index_fits upper,
      scaled_fits (k := 6) (by omega), local_requests w (by omega) hc (by omega) h2,
      scaled_fits (k := 1) (by omega), scaled_fits (k := 5) (by omega), ?_⟩
    split
    · rename_i hit
      exact ⟨index_fits hit, scaled_fits (k := 6) (by omega), rfl⟩
    · have := stop (by omega)
      exact ih (by omega) (by omega) (by omega) (by omega) (by omega)

def LocalFits (w : Nat → α) (n p c : Nat) : Prop :=
  Fits n 1 p ∧ Fits n 1 c ∧
  if c = 0 ∨ c = n then localPeriod w n p c = ⟨1, 1⟩
  else LocalFrames w n c p n 1 0 (localPeriod w n p c)

theorem local_space (hp : Least (Period w n) p) (hc : c ≤ n) : LocalFits w n p c := by
  have pn := hp.1.2.1
  refine ⟨index_fits pn, index_fits hc, ?_⟩
  unfold localPeriod
  split
  · rfl
  · exact local_frames hp hc (Nat.le_refl _) (by decide) hp.1.1 (by omega) (by decide)

/-- The actual preprocessing calls and every possible local query made with
their result. A constant word skips the repeated-prefix calculation. -/
def PrimitiveFits (w : Nat → α) (n : Nat) : Prop :=
  let p := (period w n).value
  BorderFrames w n n 1 0 0 (period w n) ∧
  (1 < p → PrefixFrames w n p (p + n) 1 1 0 0 (longest w n p)) ∧
  ∀ c, c ≤ n → LocalFits w n p c

theorem primitive_space (w : Nat → α) (hn : 0 < n) : PrimitiveFits w n :=
  ⟨period_space w hn, fun _ => longest_space (period_spec w hn),
    fun _ hc => local_space (period_spec w hn) hc⟩

end Leftmost.TimedScan

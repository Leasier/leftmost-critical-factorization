import FetchWork

/-!
# Bounded intermediate data

Here one word has `n.log2 + 1` bits. The bounds count the sizes of values,
independently of Lean object headers or any particular allocator. In addition
to a packed table, a refresh needs one accumulator. Candidate and matching
outputs are bounded even when they include false positives for the scan.
-/

namespace Leftmost.TimedScan

open PrimitiveOps Window

universe u
variable {α : Type u} {w : Nat → α}
variable {n p h lo hi x k : Nat}

def Fits (n words x : Nat) : Prop := x < 2^(words * (n.log2 + 1))

theorem index_fits (h : x ≤ n) : Fits n 1 x := by
  rw [Fits, Nat.one_mul]
  by_cases zero : n = 0
  · rw [show x = 0 by omega]
    exact Nat.two_pow_pos _
  exact Nat.lt_of_le_of_lt h ((Nat.log2_lt zero).mp (Nat.lt_succ_self _))

theorem scaled_fits (h : x ≤ 2^k*n) : Fits n (k+1) x := by
  have base := index_fits (Nat.le_refl n)
  rw [Fits, Nat.one_mul] at base
  apply Nat.lt_of_lt_of_le
    (Nat.lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_left base (Nat.two_pow_pos k)))
  rw [← Nat.pow_add, Nat.succ_mul, Nat.mul_add, Nat.mul_one]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The tag of a matching summary needs two bits. Each index occupies one
word, for three indices at most, regardless of how many matches occur. -/
def SummaryFits (n : Nat) : Summary → Prop
  | .empty => True
  | .single x => Fits n 1 x
  | .many x y z => Fits n 1 x ∧ Fits n 1 y ∧ Fits n 1 z

theorem summary_fits {summary : Summary} (valid : Valid w p h lo hi summary)
    (high : hi ≤ n+1) : SummaryFits n summary := by
  have one (i : Nat) (hit : Hit w p h lo hi i) : Fits n 1 i := by
    have := hit.2.1
    exact index_fits (by omega)
  cases summary with
  | empty => trivial
  | single x => exact one _ valid.1
  | many x y z => exact ⟨one _ valid.first, one _ valid.second, one _ valid.last⟩

variable [DecidableEq α]

private theorem report_bounds {l r F L s d a G : Nat}
    (hit : (a,G) ∈ report w l r F L s h lo hi d) :
    a ≤ r ∧ G ≤ r := by
  unfold report at hit
  split at hit
  · rename_i checked
    have stop := checked.2.2.1
    have right := (rightEnd_spec (g := d) w (by omega) stop).2.1
    dsimp only at hit
    split at hit
    · simp only [List.mem_singleton, Prod.mk.injEq] at hit
      omega
    · contradiction
  · contradiction

/-- The payload of a candidate list needs at most 224 index words. -/
def CandidatesFit (n : Nat) (xs : List (Nat × Nat)) : Prop :=
  xs.length ≤ 112 ∧ ∀ a G, (a,G) ∈ xs → Fits n 1 a ∧ Fits n 1 G

theorem candidates_fit (w : Nat → α) (n L h lo hi F : Nat) :
    CandidatesFit n (candidateList w n L h lo hi F).value := by
  rw [candidateList_eq]
  refine ⟨candidates_length .., ?_⟩
  intro a G hit
  unfold candidates at hit
  obtain ⟨_, _, found⟩ := List.mem_flatMap.mp hit
  unfold anchor at found
  split at found
  · obtain ⟨_, _, pair⟩ := List.mem_flatMap.mp found
    obtain ⟨hle, hge⟩ := report_bounds pair
    exact ⟨index_fits (by omega), index_fits (by omega)⟩
  · contradiction

theorem cells_fit (w : Nat → α) (n b cell : Nat) :
    CandidatesFit n (cells w n b cell).value := candidates_fit ..

/-- Each anchor needs at most two additional words for the offsets.
The upper limit of the window is clipped to the input length. -/
theorem offsets_fit {r : Nat} (w : Nat → α) (l s h lo hi : Nat) (hr : r ≤ n) :
    (offsets w l r s h lo hi).length ≤ 2 ∧
    ∀ d, d ∈ offsets w l r s h lo hi → Fits n 1 d := by
  refine ⟨offsets_length .., ?_⟩
  intro d hit
  apply index_fits
  unfold offsets at hit
  have valid := summarize_spec w s h (s + lo) (min (s + hi) (r + 1 - h))
  split at hit
  · contradiction
  · rename_i x eq
    rw [eq] at valid
    have := valid.1.2.1
    simp only [List.mem_singleton] at hit
    omega
  · rename_i x y z eq
    rw [eq] at valid
    have hx := valid.first.2.1
    have hz := valid.last.2.1
    have hy := valid.greatest y valid.second
    have left : leftEnd w l x (y-x) ≤ x := Nat.sub_le _ _
    have right := (rightEnd_spec (g := y-x) (b := z+h) (hi := r) w (by omega) (by omega)).2.1
    dsimp only at hit
    split at hit <;> simp at hit <;> omega

/-! ## Packed update accumulator -/

/-- Follow the actual high-to-low accumulator of `packLoop`. Both the
unshifted accumulator and the shifted temporary fit in a second table.
The new low field occupies 30 bits. -/
def PackFits (n : Nat) (f : Nat → Slot) : Nat → Nat → Prop
  | 0, acc => Fits n 240 acc
  | k+1, acc =>
    Fits n 240 acc ∧ Fits n 240 (acc <<< 30) ∧ (f k).encode < 2^30 ∧
    PackFits n f k ((f k).encode + (acc <<< 30))

theorem packLoop_fits {f : Nat → Slot} {acc : Nat}
    (valid : ∀ i, i < k → (f i).Valid) (fit : Fits n 240 (packLoop f k acc)) :
    PackFits n f k acc := by
  induction k generalizing acc with
  | zero => exact fit
  | succ k ih =>
    rw [packLoop] at fit
    have le (a : Nat) : a ≤ packLoop f k a := by
      rw [packLoop_eq]
      have := Nat.mul_le_mul_right a (Nat.two_pow_pos (30*k))
      rw [Nat.one_mul] at this
      omega
    have shifted : acc <<< 30 ≤ packLoop f k ((f k).encode + (acc <<< 30)) :=
      Nat.le_trans (Nat.le_add_left _ _) (le _)
    have small : acc ≤ acc <<< 30 := by
      rw [Nat.shiftLeft_eq]
      exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    exact ⟨Nat.lt_of_le_of_lt (Nat.le_trans small shifted) fit, Nat.lt_of_le_of_lt shifted fit,
      Slot.encode_lt (valid k (by omega)), ih (fun i hi => valid i (by omega)) fit⟩

theorem table_fits {table : Nat} (hp : 0 < p) (hpn : p ≤ n)
    (fit : table < 2^(30 * capacity p)) : Fits n 240 table := by
  apply Nat.lt_of_lt_of_le fit
  apply Nat.pow_le_pow_right (by decide)
  have := log2_mono hp hpn
  unfold capacity
  omega

theorem refresh_fits {old : Nat} {f : Nat → Slot} (hp : 0 < p) (hpn : p ≤ n)
    (valid : ∀ i, i < k → (f i).Valid) (bound : k ≤ capacity p)
    (fit : old < 2^(30 * capacity p)) : PackFits n f k (old >>> (30*k)) :=
  packLoop_fits valid (table_fits hp hpn (refresh_lt valid bound fit))

end Leftmost.TimedScan

import CallSpace

/-!
# Scratch registers in a candidate cell

These checks cover every anchor of a requested cell. The two periodic
extensions at each end are needed only when there are multiple reports.
The ordinary equality extension is guarded by both the distance test
and the complete-block check.
-/

namespace Leftmost.TimedScan

open PrimitiveOps Window

universe u
variable {α : Type u} [DecidableEq α] {w : Nat → α}
variable {n b cell lo hi l r s h : Nat}

/-- Extending the two periodic intervals on the multiple-hit path. -/
def OffsetFits (w : Nat → α) (n l r s h lo hi : Nat) : Prop :=
  match (probe w s h (s + lo) (min (s + hi) (r + 1 - h))).value with
  | .empty | .single _ => True
  | .many x y z =>
    let g := y - x
    Fits n 1 g ∧ RightScanFits w n r (z + h) g ∧ RightScanFits w n r (s + h) g ∧
    LeftScanFits w n l x g ∧ LeftScanFits w n l s g

private theorem offset_scans_fit (w : Nat → α) (hn : 0 < n) (hr : r ≤ n)
    (hs : s + h ≤ r) (hw : hi ≤ lo + h) :
    OffsetFits w n l r s h lo hi := by
  have valid := probe_spec w s h (s + lo) (min (s + hi) (r + 1 - h))
  unfold OffsetFits
  split
  · trivial
  · trivial
  · rename_i x y z eq
    rw [eq] at valid
    have hg := (short_window valid (by omega)).2.1
    have hx := valid.first.2.1
    have hz := valid.last.2.1
    exact ⟨index_fits (by omega), right_scan_fits w hn (by omega) (by omega) hr,
      right_scan_fits w hn (by omega) hs hr, left_scan_fits w hn (by omega) l,
      left_scan_fits w hn (by omega) l⟩

/-- The at most two trial offsets and their guarded comparisons. -/
def AnchorFits (w : Nat → α) (n l r s h lo hi : Nat) : Prop :=
  QueryFits w n s h (s + lo) (min (s + hi) (r + 1 - h)) ∧
  OffsetFits w n l r s h lo hi ∧ (offsets w l r s h lo hi).length ≤ 2 ∧
  ∀ d, d ∈ offsets w l r s h lo hi → Fits n 1 d ∧
    (lo ≤ d ∧ d < hi ∧ s + d + h ≤ r →
      AnchorScanFits w n s d h ∧
      (testSame w s (s + d) h = true →
        LeftScanFits w n l s d ∧ RightScanFits w n r (s + d + h) d))

theorem anchor_fits (w : Nat → α) (hn : 0 < n) (hr : r ≤ n) (hs : s + h ≤ r)
    (hl : lo ≤ 8 * n) (hw : hi ≤ lo + h) :
    AnchorFits w n l r s h lo hi := by
  obtain ⟨length, valid⟩ := offsets_fit w l s h lo hi hr
  refine ⟨anchor_query_fits w hn hs hr hl, offset_scans_fit w hn hr hs hw, length, ?_⟩
  intro d mem
  refine ⟨valid d mem, ?_⟩
  rintro ⟨_, _, hd⟩
  exact ⟨anchor_scan_fits w hn hd hr, fun _ =>
    ⟨left_scan_fits w hn (by omega) l, right_scan_fits w hn (by omega) hd hr⟩⟩

/-- The same registers cover all 56 potential anchor slots and all
bucket numbers on an available scale, including unused slots. -/
def CellFits (w : Nat → α) (n b cell : Nat) : Prop :=
  let L := bandScale b
  let h := bandWidth b
  let F := cell * L
  let l := F - 4 * L
  let r := min n (F + 3 * L)
  Fits n 1 L ∧ Fits n 1 h ∧ Fits n 4 (bandLo b) ∧ Fits n 2 (bandHi b) ∧
  Fits n 1 cell ∧ Fits n 1 F ∧ Fits n 1 l ∧ Fits n 1 r ∧
  CandidatesFit n (cells w n b cell).value ∧ Fits n 13 (cells w n b cell).work ∧
  ∀ i, i < 56 →
    let s := l + i * h
    Fits n 7 i ∧ Fits n 7 s ∧
    (s + h ≤ r → AnchorFits w n l r s h (bandLo b) (bandHi b))

theorem cell_fits (w : Nat → α) (hn : 0 < n) (hL : bandScale b ≤ n)
    (hF : cell * bandScale b ≤ n) : CellFits w n b cell := by
  have pos := bandScale_pos b
  have hh := twice_bandWidth_le b
  have small : bandWidth b ≤ n := by omega
  have low : bandLo b ≤ 8 * n := by
    have := Nat.mul_le_mul (by omega : b % 8 ≤ 7) small
    unfold bandLo
    omega
  have high : bandHi b ≤ 2 * n := by unfold bandHi; omega
  have cost := cells_work w n b cell
  have base := Nat.le_trans (Nat.le_mul_of_pos_right cell pos) hF
  refine ⟨index_fits hL, index_fits small, scaled_fits (k := 3) low,
    scaled_fits (k := 1) high, index_fits base, index_fits hF,
    index_fits (by omega), index_fits (Nat.min_le_left _ _), cells_fit ..,
    scaled_fits (k := 12) (by omega), ?_⟩
  intro i hi
  have := Nat.mul_le_mul (by omega : i ≤ 55) small
  exact ⟨scaled_fits (k := 6) (by omega), scaled_fits (k := 6) (by omega),
    fun hs => anchor_fits w hn (Nat.min_le_left _ _) hs low (bandHi_le b)⟩

end Leftmost.TimedScan

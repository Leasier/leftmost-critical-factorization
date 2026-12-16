import Window

/-!
# Local candidate enumeration (Lemma 5.1)

The algorithm uses two extreme offsets per anchor. A period mismatch
inside an unbordered half must be reached simultaneously in its two
copies. Thus a genuine offset is a difference of maximal left endpoints
or of maximal right endpoints. The argument also covers events whose
extension stops at the end of the input.
-/

namespace Leftmost
namespace Window

universe u
variable {α : Type u} {w : Nat → α}
variable {l r s h lo hi q d g x z F L H : Nat}

private theorem transfer (run : Run w q (q + d) d) {i : Nat}
    (hl : q ≤ i) (hr : i + g < q + d) :
    w i = w (i + g) ↔ w (i + d) = w (i + d + g) := by
  rw [run i hl (by omega), run (i + g) (by omega) hr,
      show i + g + d = i + d + g by omega]

/-- An anchor in the first half of an unbordered square cannot lie
inside two periodic intervals with both pairs of endpoints misaligned. -/
theorem endpoint_difference {l₀ r₀ l₁ r₁ : Nat}
    (src : Maximal w l r s (s + h) g l₀ r₀)
    (dst : Maximal w l r x (z + h) g l₁ r₁)
    (hg : 0 < g) (hgh : g < h) (hl : l ≤ q) (hqs : q ≤ s) (hs : s + h ≤ q + d)
    (hr : q + 2 * d ≤ r) (hx : x ≤ s + d) (hz : s + d ≤ z)
    (run : Run w q (q + d) d) (unb : Unbordered w q d) :
    d = l₁ - l₀ ∨ d = r₁ - r₀ := by
  obtain ⟨_, ls, rs, _, ps, fls, frs⟩ := src
  obtain ⟨_, lt, rt, _, pt, flt, frt⟩ := dst
  by_cases left : q < l₀
  · left
    have hle : l₀ + d ≤ l₁ := by
      apply Nat.le_of_not_gt
      intro h
      apply fls (by omega)
      apply (transfer run (by omega : q ≤ l₀ - 1) (by omega : l₀ - 1 + g < q + d)).mpr
      exact pt _ (by omega) (by omega)
    have hge : l₁ ≤ l₀ + d := by
      apply Nat.le_of_not_gt
      intro h
      have e := (transfer (g := g) run (by omega : q ≤ l₁ - 1 - d)
        (by omega)).mp (ps _ (by omega) (by omega))
      rw [show l₁ - 1 - d + d = l₁ - 1 by omega] at e
      exact flt (by omega) e
    omega
  right
  -- If the left end has not been reached, the right one must be.
  have right : r₀ < q + d := by
    apply Nat.lt_of_not_ge
    intro h
    exact unb g hg (by omega) (fun i il ir => ps i (by omega) (by omega))
  have hle : r₁ ≤ r₀ + d := by
    apply Nat.le_of_not_gt
    intro h
    have e := (transfer (g := g) run (by omega : q ≤ r₀ - g) (by omega)).mpr
      (pt _ (by omega) (by omega))
    rw [show r₀ - g + g = r₀ by omega] at e
    exact frs (by omega) e
  have hge : r₀ + d ≤ r₁ := by
    apply Nat.le_of_not_gt
    intro h
    have e := (transfer (g := g) run (by omega : q ≤ r₁ - g - d) (by omega)).mp
      (ps _ (by omega) (by omega))
    rw [show r₁ - g - d + d = r₁ - g by omega, show r₁ - g + g = r₁ by omega] at e
    exact frt (by omega) e
  omega

variable [DecidableEq α]

/-- `lo, hi` bound offsets. The matching stream reports absolute starts. -/
def offsets (w : Nat → α) (l r s h lo hi : Nat) : List Nat :=
  match summarize w s h (s + lo) (min (s + hi) (r + 1 - h)) with
  | .empty => []
  | .single x => [x - s]
  | .many x y z =>
    let g := y - x
    let right := rightEnd w r (z + h) g - rightEnd w r (s + h) g
    let left := leftEnd w l x g - leftEnd w l s g
    if right = left then [right] else [right, left]

theorem offsets_length (w : Nat → α) (l r s h lo hi : Nat) :
    (offsets w l r s h lo hi).length ≤ 2 := by
  unfold offsets
  split
  · decide
  · exact Nat.le_succ 1
  · dsimp only
    split <;> simp

theorem offsets_complete (hlo : lo ≤ d) (hhi : d < hi) (hw : hi ≤ lo + h)
    (hl : l ≤ q) (hqs : q ≤ s) (hs : s + h ≤ q + d) (hr : q + 2 * d ≤ r)
    (run : Run w q (q + d) d) (unb : Unbordered w q d) :
    d ∈ offsets w l r s h lo hi := by
  let b := min (s + hi) (r + 1 - h)
  have hit : Hit w s h (s + lo) b (s + d) := by
    unfold b
    refine ⟨by omega, by omega, ?_⟩
    intro i hi'
    rw [show s + d + i = s + i + d by omega]
    exact run _ (by omega) (by omega)
  have spec := summarize_spec w s h (s + lo) b
  unfold offsets
  generalize e : summarize w s h (s + lo) (min (s + hi) (r + 1 - h)) = u
  unfold b at spec
  rw [e] at spec
  cases u with
  | empty => exact False.elim (spec _ hit)
  | single x =>
    have := spec.2 _ hit
    simp only [List.mem_singleton]
    omega
  | many x y z =>
    change Span w s h (s + lo) b x y z at spec
    have hwidth : b ≤ s + lo + h := by unfold b; omega
    obtain ⟨hg, hgh, _⟩ := short_window spec hwidth
    obtain ⟨p₀, p₁⟩ := spec.periods hwidth
    have hxl := spec.first.1
    have hz := spec.last.2.1
    have hz' : z + h ≤ r := by unfold b at hz; omega
    have hzx := spec.greatest _ spec.first
    have src := extend_period (by omega : l ≤ s) (by omega : s + h ≤ r)
      (by omega : s + (y - x) ≤ s + h) p₀
    have dst := extend_period (by omega : l ≤ x) hz'
      (by omega : x + (y - x) ≤ z + h) p₁
    have found := endpoint_difference src dst hg hgh hl hqs hs hr
      (spec.least _ hit) (spec.greatest _ hit) run unb
    dsimp only
    split <;> simp only [List.mem_cons, List.not_mem_nil] <;> omega

/-- Retain precisely the offsets passing the full comparison-run check. -/
def report (w : Nat → α) (l r F L s h lo hi d : Nat) : List (Nat × Nat) :=
  if lo ≤ d ∧ d < hi ∧ s + d + h ≤ r ∧ Same w s (s + d) h then
    let S := leftEnd w l s d
    let v := rightEnd w r (s + d + h) d - d
    if F ≤ v ∧ v < F + L ∧ S + d ≤ v then [(d, v)] else []
  else []

private theorem report_length (w : Nat → α) (l r F L s h lo hi d : Nat) :
    (report w l r F L s h lo hi d).length ≤ 1 := by
  unfold report
  split
  · dsimp only
    split <;> simp
  · simp

private theorem report_complete (hlo : lo ≤ d) (hhi : d < hi)
    (hl : l ≤ q) (hqs : q ≤ s) (hs : s + h ≤ q + d)
    (hqH : q + d ≤ H) (hr : H + d ≤ r) (hf : F ≤ H) (hc : H < F + L)
    (run : Run w q H d) (fail : H + d < r → w H ≠ w (H + d)) :
    (d, H) ∈ report w l r F L s h lo hi d := by
  have matchAt : Same w s (s + d) h := by
    intro i hi'
    rw [show s + d + i = s + i + d by omega]
    exact run _ (by omega) (by omega)
  obtain ⟨_, ls, _, lf⟩ := leftEnd_spec w d (by omega : l ≤ s)
  have beginAt : leftEnd w l s d ≤ q := by
    apply Nat.le_of_not_gt
    intro h
    exact lf (by omega) (run _ (by omega) (by omega))
  obtain ⟨br, rr, rp, rf⟩ :=
    rightEnd_spec w (by omega : d ≤ s + d + h) (by omega : s + d + h ≤ r)
  have endAt : rightEnd w r (s + d + h) d - d = H := by
    rcases Nat.lt_trichotomy (rightEnd w r (s + d + h) d - d) H with e | e | e
    · have f := run _ (by omega : q ≤ rightEnd w r (s + d + h) d - d) e
      rw [Nat.sub_add_cancel (by omega)] at f
      exact False.elim (rf (by omega) f)
    · exact e
    · exact False.elim (fail (by omega) (rp H (by omega) e))
  have inside : s + d + h ≤ r := by omega
  have enough : leftEnd w l s d + d ≤ H := by omega
  simp [report, hlo, hhi, inside, matchAt, endAt, hf, hc, enough]

def anchor (w : Nat → α) (l r F L s h lo hi : Nat) : List (Nat × Nat) :=
  if s + h ≤ r then
    (offsets w l r s h lo hi).flatMap (report w l r F L s h lo hi)
  else []

private theorem flatMap_bound {β γ : Type} (xs : List β) (f : β → List γ) (b : Nat)
    (bound : ∀ x, (f x).length ≤ b) : (xs.flatMap f).length ≤ xs.length * b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := bound x
    omega

theorem anchor_length (w : Nat → α) (l r F L s h lo hi : Nat) :
    (anchor w l r F L s h lo hi).length ≤ 2 := by
  unfold anchor
  split
  · apply Nat.le_trans (flatMap_bound _ _ 1 (report_length w l r F L s h lo hi))
    rw [Nat.mul_one]
    exact offsets_length _ _ _ _ _ _ _
  · simp

theorem anchor_complete (hlo : lo ≤ d) (hhi : d < hi) (hw : hi ≤ lo + h)
    (hl : l ≤ q) (hqs : q ≤ s) (hs : s + h ≤ q + d)
    (hqH : q + d ≤ H) (hr : H + d ≤ r) (hf : F ≤ H) (hc : H < F + L)
    (run : Run w q H d) (fail : H + d < r → w H ≠ w (H + d))
    (unb : Unbordered w q d) :
    (d, H) ∈ anchor w l r F L s h lo hi := by
  have square : Run w q (q + d) d := fun i il ir => run i il (by omega)
  have off := offsets_complete hlo hhi hw hl hqs hs (by omega : q + 2 * d ≤ r) square unb
  have rep := report_complete hlo hhi hl hqs hs hqH hr hf hc run fail
  unfold anchor
  split
  · exact List.mem_flatMap.mpr ⟨d, off, rep⟩
  · omega

/-- A complete grid anchor sits in every sufficiently long factor of the
window. The window length and grid spacing bound its index by 55. -/
theorem anchor_exists (hp : 0 < h) (hlen : 2 * h ≤ d + 1) (hl : l ≤ q)
    (hr : q + d ≤ r) (hw : r ≤ l + 56 * h) :
    ∃ i, i < 56 ∧ q ≤ l + i * h ∧ l + i * h + h ≤ q + d := by
  let i := (q - l + h - 1) / h
  have e := Nat.mod_add_div (q - l + h - 1) h
  have small := Nat.mod_lt (q - l + h - 1) hp
  change _ + h * i = _ at e
  rw [Nat.mul_comm h i] at e
  refine ⟨i, ?_, by omega, by omega⟩
  apply Nat.lt_of_not_ge
  intro big
  have := Nat.mul_le_mul_right h big
  omega

omit [DecidableEq α] in
/-- Translate the unbordered left half by a whole number of periods,
so that it still precedes the endpoint by at least one period and less
than two. No mismatch assumption is needed here. -/
theorem final_copy (hd : 0 < d) (hdx : d ≤ x) (hx : x ≤ H)
    (run : Run w (x - d) H d) (unb : Unbordered w (x - d) d) :
    ∃ q, x - d ≤ q ∧ q + d ≤ H ∧ H < q + 2 * d ∧ Unbordered w q d := by
  have move : ∀ i : Nat, x + d * i ≤ H → Unbordered w (x - d + d * i) d := by
    intro i hi
    induction i with
    | zero => simpa using unb
    | succ i ih =>
      rw [Nat.mul_succ] at hi ⊢
      rw [← Nat.add_assoc]
      intro e he hed bad
      apply ih (by omega) e he hed
      intro t tl tr
      rw [run t (by omega) (by omega), run (t + e) (by omega) (by omega),
          show t + e + d = t + d + e by omega]
      exact bad _ (by omega) (by omega)
  have e := Nat.mod_add_div (H - x) d
  have small := Nat.mod_lt (H - x) hd
  exact ⟨x - d + d * ((H - x) / d), by omega, by omega, by omega,
    move _ (by omega)⟩

end Window

open Window

universe v
variable {α : Type v} [DecidableEq α] {w : Nat → α}
variable {n L h lo hi F x d H : Nat}

/-- The ordered candidate list for the cell `[F,F+L)`, with bucket
`[lo,hi)` and anchor width `h`. Repeated reports keep their order. -/
def candidates (w : Nat → α) (n L h lo hi F : Nat) : List (Nat × Nat) :=
  let l := F - 4 * L
  let r := min n (F + 3 * L)
  (List.range 56).flatMap fun i => anchor w l r F L (l + i * h) h lo hi

theorem candidates_length (w : Nat → α) (n L h lo hi F : Nat) :
    (candidates w n L h lo hi F).length ≤ 112 := by
  unfold candidates
  dsimp only
  apply Nat.le_trans (Window.flatMap_bound _ _ 2 (fun i => anchor_length _ _ _ _ _ _ _ _ _))
  simp

/-- Completeness for all internal events, including those after the
first critical cut. The hypotheses allow both singleton and dyadic buckets. -/
theorem candidates_complete (hp : 0 < h) (hL : L ≤ 8 * h) (hlen : 2 * h ≤ L + 1)
    (hdL : L ≤ d) (hdu : d < 2 * L) (hlo : lo ≤ d) (hhi : d < hi) (hw : hi ≤ lo + h)
    (hf : F ≤ H) (hc : H < F + L)
    (hd : 0 < d) (hdx : d ≤ x) (hx : x ≤ H) (hn : H + d ≤ n)
    (run : Run w (x - d) H d) (fail : H + d < n → w H ≠ w (H + d))
    (unb : Unbordered w (x - d) d) :
    (d, H) ∈ candidates w n L h lo hi F := by
  obtain ⟨q, hq, hqH, hHq, good⟩ := final_copy hd hdx hx run unb
  let l := F - 4 * L
  let r := min n (F + 3 * L)
  have hl : l ≤ q := by unfold l; omega
  have hr : H + d ≤ r := by unfold r; omega
  have width : r ≤ l + 56 * h := by unfold r l; omega
  obtain ⟨i, hi', lower, upper⟩ := anchor_exists hp (by omega : 2 * h ≤ d + 1)
    hl (by omega : q + d ≤ r) width
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi', ?_⟩
  apply anchor_complete hlo hhi hw hl lower upper hqH hr hf hc _ _ good
  · exact fun t tl tr => run t (by omega) tr
  · exact fun h => fail (by unfold r at h; omega)

end Leftmost

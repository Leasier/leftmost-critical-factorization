import Probe
import Candidates

/-!
# Work of one candidate list

`probe` runs the matcher on the short anchor window.
Each pair of left/right extensions of a periodic interval is charged
at most the size of the enclosing window. Each report additionally pays
for one comparison of length `h`. All the lists in the executable clients
are bounded independently of `n` (56 anchors, two offsets, 112 outputs).
-/

namespace Leftmost.PrimitiveOps

open Window

universe u
variable {α : Type u} [DecidableEq α] {w : Nat → α}
variable {n L h lo hi l r F s d : Nat}

/-- Inline a bounded expansion for each element, adding a unit for the step. -/
private def collect {β γ : Type} (f : β → Timed (List γ)) : List β → Timed (List γ)
  | [] => ⟨[], 0⟩
  | a :: xs =>
    let u := f a
    let v := collect f xs
    ⟨u.value ++ v.value, u.work + 1 + v.work⟩

private theorem collect_value {β γ : Type} (f : β → Timed (List γ)) (xs : List β) :
    (collect f xs).value = xs.flatMap (fun x => (f x).value) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [collect, ih]

private theorem collect_work {β γ : Type} (f : β → Timed (List γ)) (xs : List β)
    (b : Nat) (bound : ∀ x, (f x).work ≤ b) :
    (collect f xs).work ≤ xs.length * (b + 1) := by
  induction xs with
  | nil => simp [collect]
  | cons x xs ih =>
    rw [collect, List.length_cons, Nat.succ_mul]
    dsimp only
    have := bound x
    omega

private def offsetCall (w : Nat → α) (l r s h lo hi : Nat) : Timed (List Nat) :=
  let stream := probe w s h (s + lo) (min (s + hi) (r + 1 - h))
  match stream.value with
  | .empty => ⟨[], stream.work + 1⟩
  | .single x => ⟨[x - s], stream.work + 1⟩
  | .many x y z =>
    let g := y - x
    let right := rightEnd w r (z + h) g - rightEnd w r (s + h) g
    let left := leftEnd w l x g - leftEnd w l s g
    ⟨if right = left then [right] else [right, left], stream.work + 2 * (r - l) + 3⟩

private theorem offset_value :
    (offsetCall w l r s h lo hi).value = offsets w l r s h lo hi := by
  unfold offsetCall offsets
  dsimp only
  rw [Valid.unique (probe_spec w s h (s + lo) (min (s + hi) (r + 1 - h)))
    (summarize_spec ..)]
  cases summarize w s h (s + lo) (min (s + hi) (r + 1 - h)) <;> rfl

private theorem offset_work (hw : hi ≤ lo + h) :
    (offsetCall w l r s h lo hi).work ≤ 3 * h + 2 * (r - l) + 4 := by
  have := probe_work w s h (s + lo) (min (s + hi) (r + 1 - h))
  unfold offsetCall
  dsimp only
  split <;> dsimp only <;> omega

/-- A direct comparison scans one symbol at a time, tail-recursively,
until the first mismatch or the end of the anchor. -/
def testSame (w : Nat → α) (a b h : Nat) : Bool :=
  decide (seek (fun i => w (a + i) ≠ w (b + i)) 0 h = h)

theorem testSame_spec (w : Nat → α) (a b h : Nat) :
    testSame w a b h = true ↔ Same w a b h := by
  rw [testSame, decide_eq_true_eq]
  have f := seek_spec (fun i => w (a + i) ≠ w (b + i)) 0 h
  constructor
  · intro done i ih
    exact Classical.byContradiction (f.2.2.2 i (Nat.zero_le _) (by omega))
  · intro same
    apply Nat.le_antisymm (by omega)
    exact Nat.le_of_not_gt fun lt => f.2.2.1 (by omega) (same _ lt)

private def reportCall (w : Nat → α) (l r F L s h lo hi d : Nat) :
    Timed (List (Nat × Nat)) :=
  if lo ≤ d ∧ d < hi ∧ s + d + h ≤ r then
    if testSame w s (s + d) h then
      let S := leftEnd w l s d
      let v := rightEnd w r (s + d + h) d - d
      ⟨if F ≤ v ∧ v < F + L ∧ S + d ≤ v then [(d, v)] else [], h + (r - l) + 2⟩
    else ⟨[], h + 1⟩
  else ⟨[], h + 1⟩

private theorem report_value :
    (reportCall w l r F L s h lo hi d).value = report w l r F L s h lo hi d := by
  unfold reportCall report
  simp only [testSame_spec]
  split
  · rename_i range
    simp only [range.1, range.2.1, range.2.2, true_and]
    split <;> rfl
  · rename_i miss
    rw [ite_eq_right (fun ok => miss ⟨ok.1, ok.2.1, ok.2.2.1⟩)]

private theorem report_work :
    (reportCall w l r F L s h lo hi d).work ≤ h + (r - l) + 2 := by
  unfold reportCall
  split
  · split <;> dsimp only <;> omega
  · dsimp only
    omega

private def anchorCall (w : Nat → α) (l r F L s h lo hi : Nat) :
    Timed (List (Nat × Nat)) :=
  if s + h ≤ r then
    let off := offsetCall w l r s h lo hi
    let out := collect (reportCall w l r F L s h lo hi) off.value
    ⟨out.value, off.work + out.work + 1⟩
  else ⟨[], 1⟩

private theorem anchor_value :
    (anchorCall w l r F L s h lo hi).value = anchor w l r F L s h lo hi := by
  unfold anchorCall anchor
  split
  · simp only [collect_value, report_value, offset_value]
  · rfl

private theorem anchor_work (hw : hi ≤ lo + h) :
    (anchorCall w l r F L s h lo hi).work ≤ 5 * h + 4 * (r - l) + 11 := by
  unfold anchorCall
  split
  · dsimp only
    have off := offset_work (w := w) (l := l) (r := r) (s := s) hw
    have out := collect_work (reportCall w l r F L s h lo hi)
      (offsetCall w l r s h lo hi).value (h + (r-l) + 2) (fun _ => report_work)
    have len : (offsetCall w l r s h lo hi).value.length ≤ 2 := by
      rw [offset_value]
      exact offsets_length _ _ _ _ _ _ _
    have := Nat.mul_le_mul_right (h + (r-l) + 2 + 1) len
    omega
  · dsimp only
    omega

def candidateList (w : Nat → α) (n L h lo hi F : Nat) : Timed (List (Nat × Nat)) :=
  let l := F - 4 * L
  let r := min n (F + 3 * L)
  collect (fun i => anchorCall w l r F L (l + i * h) h lo hi) (List.range 56)

theorem candidateList_eq (w : Nat → α) (n L h lo hi F : Nat) :
    (candidateList w n L h lo hi F).value = candidates w n L h lo hi F := by
  simp only [candidateList, collect_value, anchor_value, candidates]

theorem candidateList_work (w : Nat → α) (n F : Nat) (hL : 0 < L) (hh : h ≤ L)
    (hw : hi ≤ lo + h) :
    (candidateList w n L h lo hi F).work ≤ 2520 * L := by
  unfold candidateList
  dsimp only
  apply Nat.le_trans (collect_work _ _ (5 * h + 4 * (min n (F + 3 * L) - (F - 4 * L)) + 11)
    (fun _ => anchor_work hw))
  rw [List.length_range]
  omega

end Leftmost.PrimitiveOps

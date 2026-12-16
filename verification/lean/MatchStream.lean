import Matching

/-!
# Streaming an exact matcher into a fixed-size summary

The list `xs` records the reports in the specification only. At runtime
the matching algorithm can call `pushHit` on its accumulator at each
report. The accumulator holds at most three starts, including while a
stream is in progress.
-/

namespace Leftmost.PrimitiveOps

open Window

universe u
variable {α : Type u} {w : Nat → α} {p h lo hi x y z : Nat} {xs : List Nat}

def SortedStream (w : Nat → α) (p h lo hi : Nat) (xs : List Nat) : Prop :=
  xs.Pairwise (· < ·) ∧ ∀ i, i ∈ xs ↔ Hit w p h lo hi i

def pushHit : Summary → Nat → Summary
  | .empty, t => .single t
  | .single x, t => .many x t t
  | .many x y _, t => .many x y t

private theorem final_hit (ordered : (z :: xs).Pairwise (· < ·)) (x y : Nat) :
    ∃ t, xs.foldl pushHit (.many x y z) = .many x y t ∧ t ∈ z :: xs ∧
      ∀ i, i ∈ z :: xs → i ≤ t := by
  induction xs generalizing z with
  | nil => exact ⟨z, rfl, by simp, by simp⟩
  | cons a xs ih =>
    obtain ⟨earlier, tail⟩ := List.pairwise_cons.mp ordered
    obtain ⟨t, final, mem, high⟩ := ih tail
    refine ⟨t, final, List.mem_cons_of_mem _ mem, ?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with eq | found
    · subst i
      exact Nat.le_of_lt (earlier t mem)
    · exact high i found

/-- Feeding ordered reports to `pushHit` gives the required exact summary. -/
theorem SortedStream.valid (st : SortedStream w p h lo hi xs) :
    Valid w p h lo hi (xs.foldl pushHit .empty) := by
  obtain ⟨ordered, reports⟩ := st
  cases xs with
  | nil => exact fun i hit => List.not_mem_nil ((reports i).mpr hit)
  | cons x xs =>
    have first := (reports x).mp (by simp)
    cases xs with
    | nil => exact ⟨first, fun i hit => List.mem_singleton.mp ((reports i).mpr hit)⟩
    | cons y xs =>
      obtain ⟨early, tail⟩ := List.pairwise_cons.mp ordered
      obtain ⟨t, final, mem, high⟩ := final_hit tail x y
      have xy := early y (by simp)
      have xt := early t mem
      change Valid _ _ _ _ _ (xs.foldl pushHit (.many x y y))
      rw [final]
      refine ⟨first, (reports y).mp (by simp), (reports t).mp (List.mem_cons_of_mem _ mem),
        xy, ?_, ?_, ?_⟩
      · intro i hit
        rcases List.mem_cons.mp ((reports i).mpr hit) with eq | found
        · omega
        · exact Nat.le_of_lt (early i found)
      · intro i hit later
        rcases List.mem_cons.mp ((reports i).mpr hit) with eq | found
        · omega
        rcases List.mem_cons.mp found with eq | found
        · omega
        · exact Nat.le_of_lt ((List.pairwise_cons.mp tail).1 i found)
      · intro i hit
        rcases List.mem_cons.mp ((reports i).mpr hit) with eq | found
        · omega
        · exact high i found

/-- At every pause the state is already a valid summary for the part
of the window preceding the next output. -/
theorem SortedStream.pause {ys : List Nat} (st : SortedStream w p h lo hi (xs ++ ys)) :
    ∃ stop, stop ≤ hi ∧ Valid w p h lo stop (xs.foldl pushHit .empty) := by
  cases ys with
  | nil =>
    rw [List.append_nil] at st
    exact ⟨hi, Nat.le_refl _, st.valid⟩
  | cons y ys =>
    obtain ⟨left, right, cross⟩ := List.pairwise_append.mp st.1
    have ym : y ∈ y :: ys := List.mem_cons_self
    have hy := (st.2 y).mp (List.mem_append_right xs ym)
    refine ⟨y, Nat.le_of_lt hy.2.1, SortedStream.valid ⟨left, ?_⟩⟩
    intro i
    constructor
    · intro mem
      have hit := (st.2 i).mp (List.mem_append_left _ mem)
      exact ⟨hit.1, cross i mem y ym, hit.2.2⟩
    · rintro ⟨l, r, same⟩
      have mem := (st.2 i).mpr ⟨l, Nat.lt_trans r hy.2.1, same⟩
      rcases List.mem_append.mp mem with found | found
      · exact found
      rcases List.mem_cons.mp found with eq | later
      · omega
      have := (List.pairwise_cons.mp right).1 i later
      omega

/-- Continuing with the remaining reports gives the same result as a
single pass, with no need to retain any earlier report list. -/
theorem SortedStream.resume {ys : List Nat} (st : SortedStream w p h lo hi (xs ++ ys)) :
    Valid w p h lo hi (ys.foldl pushHit (xs.foldl pushHit .empty)) := by
  rw [← List.foldl_append]
  exact st.valid

private theorem length_bound (ordered : xs.Pairwise (· < ·))
    (inside : ∀ i, i ∈ xs → lo ≤ i ∧ i < hi) : xs.length ≤ hi - lo := by
  induction xs generalizing lo with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨early, tail⟩ := List.pairwise_cons.mp ordered
    have range := inside x (by simp)
    have rest := ih (lo := x + 1) tail fun i hit =>
      ⟨early i hit, (inside i (List.mem_cons_of_mem _ hit)).2⟩
    rw [List.length_cons]
    omega

/-- At most one accumulator update per possible start. -/
theorem SortedStream.length_le (st : SortedStream w p h lo hi xs) : xs.length ≤ hi - lo :=
  length_bound st.1 fun i hit =>
    let t := (st.2 i).mp hit
    ⟨t.1, t.2.1⟩

theorem SortedStream.work_le (st : SortedStream w p h lo hi xs) :
    xs.length + 1 ≤ matchWork h lo hi := by
  unfold matchWork
  have := st.length_le
  omega

end Leftmost.PrimitiveOps

import PrimitiveSpace

/-!
# Removing the accounting register from the three search loops

Each call charges the work of a single scale and one transition. Erasing
the incoming charge leaves the value unchanged and subtracts exactly the
amount erased. The machine only needs to retain the search registers.
-/

namespace Leftmost.RAM

open PrimitiveOps

variable {w : Nat → Nat} {n p c f a L best : Nat}

private def charge (x : Timed Nat) (k : Nat) : Timed Nat := ⟨x.value, x.work + k⟩

private theorem period_charge (w : Nat → Nat) (n f L best cost k : Nat) :
    periodLoop w n f L best (cost + k) = charge (periodLoop w n f L best cost) k := by
  induction f generalizing L best cost with
  | zero => rfl
  | succ f ih =>
    rw [periodLoop, periodLoop]
    split
    · dsimp only
      rw [Nat.add_right_comm cost k _, Nat.add_right_comm (cost + _) k 1]
      exact ih _ _ _
    · rfl

private theorem prefix_charge (w : Nat → Nat) (n p f a L best cost k : Nat) :
    prefixLoop w n p f a L best (cost + k) = charge (prefixLoop w n p f a L best cost) k := by
  induction f generalizing a L best cost with
  | zero => rfl
  | succ f ih =>
    rw [prefixLoop, prefixLoop]
    split
    · dsimp only
      rw [Nat.add_right_comm cost k _, Nat.add_right_comm (cost + _) k 1]
      exact ih _ _ _ _
    · rfl

private theorem local_charge (w : Nat → Nat) (n c p f L cost k : Nat) :
    localLoop w n c p f L (cost + k) = charge (localLoop w n c p f L cost) k := by
  induction f generalizing L cost with
  | zero => rfl
  | succ f ih =>
    rw [localLoop, localLoop]
    dsimp only
    rw [Nat.add_right_comm cost k _, Nat.add_right_comm (cost + _) k 1]
    split
    · rfl
    · exact ih _ _

theorem period_next (w : Nat → Nat) (f best : Nat) (go : L < n) :
    let q := borderStep w n L (min (2 * L - 1) (n - 1))
    let next := periodLoop w n f (2 * L) (max best q.value) 0
    periodLoop w n (f + 1) L best 0 = ⟨next.value, next.work + (q.work + 1)⟩ := by
  rw [periodLoop, ite_eq_left go]
  dsimp only
  rw [Nat.add_assoc]
  exact period_charge ..

theorem prefix_next (w : Nat → Nat) (n f L best : Nat) (go : a < p) :
    let q := blockMax w n a (min p (a + L)) L
    let grow := q.value = 2 * L
    let next := prefixLoop w n p f (if grow then a else a + L)
      (if grow then 2 * L else L) (max best q.value) 0
    prefixLoop w n p (f + 1) a L best 0 = ⟨next.value, next.work + (q.work + 1)⟩ := by
  rw [prefixLoop, ite_eq_left go]
  dsimp only
  rw [Nat.add_assoc]
  exact prefix_charge ..

theorem local_next (w : Nat → Nat) (n c p f L : Nat) :
    let q := localStep w n c p L (min (2 * L - 1) n)
    let next := localLoop w n c p f (2 * L) 0
    localLoop w n c p (f + 1) L 0 =
      if q.value ≤ n then ⟨q.value, q.work + 1⟩
      else ⟨next.value, next.work + (q.work + 1)⟩ := by
  rw [localLoop]
  dsimp only
  rw [Nat.add_assoc]
  split
  · rw [Nat.zero_add]
  · exact local_charge ..

end Leftmost.RAM

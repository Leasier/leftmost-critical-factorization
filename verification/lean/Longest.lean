import BlockMax

/-!
# Longest repeated prefix (Theorem B.2)

The active interval is `[a,min p (a+L))`. Once it can be discarded the
next pointer is `a+L`, even if this overshoots `p`. The test `a < p`
prevents any access after the overshoot. Either update increases `a+L`
by exactly the current scale, giving a linear potential bound.
-/

namespace Leftmost.PrimitiveOps

open Window

universe u
variable {α : Type u} {w : Nat → α} {n p a L best v k x : Nat}

private structure Inv (w : Nat → α) (n p a L best : Nat) : Prop where
  start : 0 < a
  scale : 0 < L
  stop : a ≤ p + n
  witness : Repeated w n p best
  discarded : ∀ x k, 0 < x → x < a → x < p → Matched w n x k → k ≤ best
  enough : L ≤ best + 1

private theorem repeated_of_matched (hx : 0 < x) (hxp : x < p) (m : Matched w n x k) :
    Repeated w n p k := by
  refine ⟨x, hx, hxp, m.1, ?_⟩
  intro i hi
  rw [Nat.add_comm i x]
  exact m.2 _ hi

private theorem Inv.bound (state : Inv w n p a L best) : L ≤ n := by
  have enough := state.enough
  obtain ⟨_, _, _, _, _⟩ := state.witness
  omega

private theorem Inv.finish (state : Inv w n p a L best) (stop : p ≤ a) :
    LongestRepeat w n p best := by
  refine ⟨state.witness, ?_⟩
  rintro k ⟨x, hx, hxp, bound, eq⟩
  apply state.discarded x k hx (by omega) hxp
  refine ⟨bound, ?_⟩
  intro i hi
  rw [Nat.add_comm x i]
  exact eq i hi

private theorem Inv.update (state : Inv w n p a L best) (active : a < p)
    (answer : BlockSpec w n a (min p (a + L)) L v) :
    Inv w n p (if v = 2 * L then a else a + L)
      (if v = 2 * L then 2 * L else L) (max best v) := by
  have ha := state.start
  have hl := state.scale
  have scale := state.bound
  have large := state.enough
  have witness : Repeated w n p (max best v) := by
    rcases Nat.le_total v best with h | h
    · rw [Nat.max_eq_left h]
      exact state.witness
    rcases answer.1 with z | ⟨x, hx, hxp, _, _, m⟩
    · rw [z, Nat.max_zero]
      exact state.witness
    rw [Nat.max_eq_right h]
    exact repeated_of_matched (by omega) (by omega) m
  split
  · rename_i grow
    exact ⟨ha, by omega, state.stop, witness, fun x k hx hxa hxp m =>
      Nat.le_trans (state.discarded x k hx hxa hxp m) (Nat.le_max_left _ _), by omega⟩
  · rename_i advance
    refine ⟨by omega, hl, by omega, witness, ?_, by omega⟩
    intro x k hx hxa hxp m
    by_cases old : x < a
    · exact Nat.le_trans (state.discarded x k hx old hxp m) (Nat.le_max_left _ _)
    by_cases short : k < L
    · omega
    have kb := m.1
    have accepted := answer.2 x (min k (2 * L)) (by omega) (by omega)
      (by omega) (by omega) (m.prefix (by omega))
    have cap : v ≤ 2 * L := by
      rcases answer.1 with z | ⟨_, _, _, _, _, _⟩ <;> omega
    omega

variable [DecidableEq α]

def prefixLoop (w : Nat → α) (n p : Nat) :
    Nat → Nat → Nat → Nat → Nat → Timed Nat
  | 0, _, _, best, cost => ⟨best, cost⟩
  | f + 1, a, L, best, cost =>
    if a < p then
      let q := blockMax w n a (min p (a + L)) L
      let grow := q.value = 2 * L
      prefixLoop w n p f (if grow then a else a + L) (if grow then 2 * L else L)
        (max best q.value) (cost + q.work + 1)
    else ⟨best, cost⟩

private theorem loop_spec {fuel cost : Nat} (state : Inv w n p a L best)
    (hclock : p + n ≤ fuel + a + L) :
    LongestRepeat w n p (prefixLoop w n p fuel a L best cost).value ∧
    (prefixLoop w n p fuel a L best cost).work + 13 * (a + L) ≤ cost + 13 * (p + 2 * n) := by
  induction fuel generalizing a L best cost with
  | zero =>
    have := state.bound
    have hb := state.stop
    exact ⟨state.finish (by omega), by simp only [prefixLoop]; omega⟩
  | succ f ih =>
    rw [prefixLoop]
    split
    · rename_i active
      have hl := state.scale
      have width := Nat.min_le_right p (a + L)
      let q := blockMax w n a (min p (a + L)) L
      have step := state.update active (blockMax_spec w state.bound width)
      have charge : q.work ≤ 12 * L := blockMax_work w n hl width
      have gain : (if q.value = 2 * L then a else a + L) +
          (if q.value = 2 * L then 2 * L else L) = a + L + L := by
        split <;> omega
      have next := ih (cost := cost + q.work + 1) step (by
        unfold q at gain
        omega)
      refine ⟨next.1, ?_⟩
      have cost' := next.2
      unfold q at charge cost' gain
      rw [gain] at cost'
      dsimp only
      omega
    · have := state.bound
      have hb := state.stop
      exact ⟨state.finish (by omega), by dsimp only; omega⟩

/-- Longest prefix repeated at a shift in `[1,p)`. -/
def longest (w : Nat → α) (n p : Nat) : Timed Nat :=
  prefixLoop w n p (p + n) 1 1 0 0

private theorem longest_result (hp : Least (Period w n) p) (hp1 : 1 < p) :
    LongestRepeat w n p (longest w n p).value ∧ (longest w n p).work ≤ 39 * n := by
  have hpn := hp.1.2.1
  have init : Inv w n p 1 1 0 := by
    refine ⟨by decide, by decide, by omega, ⟨1, by decide, hp1, by omega, ?_⟩,
      ?_, by decide⟩
    · intro i hi
      omega
    · intro x k hx hxa
      omega
  have result := loop_spec (fuel := p + n) (cost := 0) init (by omega)
  unfold longest
  exact ⟨result.1, by omega⟩

theorem longest_spec (hp : Least (Period w n) p) (hp1 : 1 < p) :
    LongestRepeat w n p (longest w n p).value := (longest_result hp hp1).1

theorem longest_work (hp : Least (Period w n) p) (hp1 : 1 < p) :
    (longest w n p).work ≤ 39 * n := (longest_result hp hp1).2

theorem longest_eq (hp : Least (Period w n) p) (hp1 : 1 < p) :
    (longest w n p).value = repeatLength w n p := by
  have lhs := longest_spec hp hp1
  have rhs := repeatLength_spec hp hp1
  exact Nat.le_antisymm (rhs.2 _ lhs.1) (lhs.2 _ rhs.1)

end Leftmost.PrimitiveOps

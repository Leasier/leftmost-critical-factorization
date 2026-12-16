import Geometry

/-!
# Critical factorization on an arbitrary window

The internal cuts of a length-`p` window beginning at `l` are
`l+1, ..., l+p-1`. This is the consecutive-cuts form of the Critical
Factorization Theorem used in Section 2. A window may start at zero or
end at `n`. Neither *outer cut* itself is part of the window's interior.
-/

namespace Leftmost
universe u
variable {α : Type u} {w : Nat → α} {n p l c : Nat}

theorem Critical.interior (crit : Critical w n p c) (large : 1 < p) :
    0 < c ∧ c < n := by
  have bound := crit.1
  by_cases h : c = 0 ∨ c = n
  · have := crit.2.2 1 ⟨by decide, fun _ _ _ _ => by omega⟩
    omega
  omega

/-- Starting at a critical cut, the next complete half is unbordered.
It therefore contains a further critical cut in its interior. -/
theorem Critical.next (crit : Critical w n p c) (hp : Period w n p) (large : 1 < p)
    (room : c+p ≤ n) :
    ∃ j, c < j ∧ j < c+p ∧ Critical w n p j := by
  have half := unbordered_right crit.2 room
  obtain ⟨i, _, hi⟩ := exists_early_critical (half.leastPeriod hp.1)
  obtain ⟨lo, upper⟩ := hi.interior large
  refine ⟨c+i, by omega, by omega, by omega, hp.localAt _, ?_⟩
  intro e he
  have localHalf := he.restrict (l := c) (by omega) room
  rw [Nat.add_sub_cancel_left] at localHalf
  exact hi.2.2 e localHalf

/-- Every `p-1` consecutive internal cuts contain a critical cut. -/
theorem critical_window (hp : Least (Period w n) p) (large : 1 < p) (bound : l+p ≤ n) :
    ∃ c, l < c ∧ c < l+p ∧ Critical w n p c := by
  induction l with
  | zero =>
    obtain ⟨c, cp, hc⟩ := exists_early_critical hp
    exact ⟨c, (hc.interior large).1, by omega, hc⟩
  | succ l ih =>
    obtain ⟨c, lo, hi, hc⟩ := ih (by omega)
    by_cases step : c = l+1
    · subst c; exact hc.next hp.1 large bound
    exact ⟨c, by omega, by omega, hc⟩

/-- The outer cuts cannot be admitted in this statement. In the word `ab`,
the singleton window of cuts consisting of cut zero has no critical cut. -/
theorem end_cut_example :
    let w := fun i : Nat => i == 0
    Least (Period w 2) 2 ∧ ¬ Critical w 2 2 0 ∧ Critical w 2 2 1 ∧ ¬ Critical w 2 2 2 := by
  let w := fun i : Nat => i == 0
  have hp := globalPeriod_spec w (by decide : 0 < 2)
  rw [show globalPeriod w 2 = 2 by unfold w; decide] at hp
  obtain ⟨c, _, _, h⟩ := critical_window hp (by decide) (by decide : 0+2 ≤ 2)
  rw [show c = 1 by omega] at h
  exact ⟨hp, fun e => Nat.lt_irrefl _ (e.interior (by decide)).1, h,
    fun e => Nat.lt_irrefl _ (e.interior (by decide)).2⟩

end Leftmost

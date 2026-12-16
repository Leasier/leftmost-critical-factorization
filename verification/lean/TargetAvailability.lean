import Certificates
import NearDoubling
import Terminal

/-!
# Target creation, updates and availability

`makeTarget` is called for a decoded near-doubling source at `i` after
choosing the next cut `p`. `moveTarget` updates a single bucket. Both
`jump` and the correctness invariant use exact candidate reconstruction.
A cell test alone cannot justify a jump.
-/

namespace Leftmost

universe u
variable {α : Type u} [DecidableEq α] {w : Nat → α}
variable {n v a G A i D H C N x y J d p q b f r : Nat} {s : Option Target}

/-- Create the target only when its block fits and its endpoint has
not already been passed. A failed search leaves no new certificate. -/
def makeTarget (w : Nat → α) (n a G i D H p : Nat) : Option Target :=
  let J := target G H D
  if p ≤ J ∧ J+a ≤ H+D then
    (rankOf w n a J).map fun r =>
      ⟨r, J / scale a - p / scale a, (i-G) / quantum a⟩
  else none

/-- Expire a target when its absolute cell is strictly behind the new cell. -/
def moveTarget (b p q : Nat) (s : Option Target) : Option Target :=
  match s with
  | none => none
  | some t =>
    let shift := q / bandScale b - p / bandScale b
    if shift ≤ t.delta then some { t with delta := t.delta - shift } else none

/-- Distance to advance from the extension endpoint. A miss gives the
ordinary one-step advance. -/
def jump (w : Nat → α) (n d J p : Nat) (s : Option Target) : Nat :=
  match s with
  | none => 1
  | some t =>
    if 1 < d ∧ p / scale d + t.delta = J / scale d then
      if decode w n (bucket d) (J / scale d) t.rank = some (d,J)
      then max 1 (t.units * quantum d) else 1
    else 1

@[simp] theorem jump_one (w : Nat → α) (n J p : Nat) (s : Option Target) :
    jump w n 1 J p s = 1 := by
  cases s <;> simp [jump]

theorem jump_pos (w : Nat → α) (n d J p : Nat) (s : Option Target) :
    0 < jump w n d J p s := by
  cases s with
  | none => exact Nat.zero_lt_one
  | some t =>
    simp only [jump]
    split
    · split <;> omega
    · omega

/-- A stored target is safe for every genuine event that passes both
lookup tests. The current comparison endpoint need not yet be known. -/
structure SoundTarget (w : Nat → α) (n b p : Nat) (s : Option Target) : Prop where
  valid : ∀ t, s = some t → t.Valid
  sound : ∀ t, s = some t → ∀ ⦃x d J⦄, Event w n x d J → bucket d = b →
    p / scale d + t.delta = J / scale d →
    decode w n (bucket d) (J / scale d) t.rank = some (d,J) →
    J + max 1 (t.units * quantum d) ≤ reach w n d J

theorem sound_none : SoundTarget w n b p none :=
  ⟨fun _ h => by contradiction, fun _ h => by contradiction⟩

theorem SoundTarget.safe (st : SoundTarget w n (bucket d) p s) (ev : Event w n p d J) :
    p ≤ J ∧ J < J + jump w n d J p s ∧ J + jump w n d J p s ≤ reach w n d J := by
  have pos := jump_pos w n d J p s
  have miss : J < reach w n d J := ev.threshold.hn
  refine ⟨ev.start, by omega, ?_⟩
  cases s with
  | none => exact miss
  | some t =>
    simp only [jump]
    split
    · rename_i hit
      split
      · rename_i ok
        exact st.sound t rfl ev rfl hit.2 ok
      · exact miss
    · exact miss

theorem SoundTarget.move (st : SoundTarget w n b p s) (hpq : p ≤ q) :
    SoundTarget w n b q (moveTarget b p q s) := by
  cases s with
  | none => exact sound_none
  | some t =>
    unfold moveTarget
    dsimp only
    split
    · rename_i keep
      have old := st.valid t rfl
      refine ⟨?_, ?_⟩
      · intro t' h
        obtain rfl := Option.some.inj h
        exact ⟨old.1, Nat.le_trans (Nat.sub_le _ _) old.2.1, old.2.2⟩
      · intro t' h x d J ev e cell ok
        obtain rfl := Option.some.inj h
        apply st.sound t rfl ev e _ ok
        have hd := bandScale_bucket ev.least.1.1
        rw [e] at hd
        dsimp only at cell
        rw [hd] at keep cell
        have := Nat.div_le_div_right (c := scale d) hpq
        omega
    · exact sound_none

theorem makeTarget_sound (src : Threshold w n v a G A i)
    (cur : Threshold w n i D H C N) (upper : 3*D < 7*a) (hp : H < p) :
    SoundTarget w n (bucket a) p (makeTarget w n a G i D H p) := by
  unfold makeTarget
  dsimp only
  split
  · rename_i bounds
    cases he : rankOf w n a (target G H D) with
    | none => exact sound_none
    | some r =>
      obtain ⟨hr, dec⟩ := rankOf_spec he
      have gi := src.hn
      have ih := cur.start
      have ca := src.ch
      have ia := src.nc
      have grid := target_grid (by omega : G ≤ H) cur.least.1.1 upper
        (lt_twice_scale src.least.1.1) hp bounds.1
      have key : p / scale a + (target G H D / scale a - p / scale a) =
          target G H D / scale a := by omega
      refine ⟨?_, ?_⟩
      · intro t' h
        simp only [Option.map_some, Option.some.injEq] at h
        subst t'
        exact ⟨hr, grid.2, units_lt (by omega : i-G < a)⟩
      · intro t' h x d J ev e cell ok
        simp only [Option.map_some, Option.some.injEq] at h
        subst t'
        have sameScale : scale d = scale a := by
          rw [← bandScale_bucket ev.least.1.1, e, bandScale_bucket src.least.1.1]
        dsimp only at cell ok
        rw [sameScale, key] at cell
        rw [e, sameScale, ← cell, dec] at ok
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ok)
        have sound := target_sound src cur bounds.2
        have step := (rounded_spec (a := a) (by omega : 0 < i-G)).1
        rw [src.transfer ev sound]
        exact Nat.add_le_add_left step _
  · exact sound_none

/-! ## Availability of a required reuse target (Lemma 6.1) -/

/-- The correct rank, relative cell and quantized distance while a
required endpoint lies ahead. The displacement may be nonzero at lookup. -/
def LiveTarget (w : Nat → α) (n a J f p : Nat) (s : Option Target) : Prop :=
  1 < a ∧ p ≤ J ∧ ∃ r, rankOf w n a J = some r ∧
    s = some ⟨r, J / scale a - p / scale a, f / quantum a⟩

/-- When the event at `y` can still be reached, the rank exists and
both guards of the creation rule pass. -/
theorem makeTarget_live (src : Threshold w n v a G A i)
    (cur : Threshold w n i D H C N) (upper : 3*D < 7*a)
    (hp : H < p) (py : p ≤ y) (yn : y < N) (ev : Event w n y a J) :
    LiveTarget w n a J (N-J) p (makeTarget w n a G i D H p) := by
  obtain ⟨eq, fit, threshold, same⟩ :=
    (near_reuse src cur upper).hit (by omega) yn ev.threshold
  have distance : N-J = i-G := by
    have := src.transfer ev same
    omega
  have yj := ev.start
  have ch := cur.ch
  obtain ⟨r, hr⟩ := ev.ranked
  refine ⟨ev.weight, by omega, r, hr, ?_⟩
  unfold makeTarget
  dsimp only
  rw [← eq, ite_eq_left (by omega : p ≤ J ∧ J+a ≤ H+D), hr, distance]
  rfl

/-- The stored displacement tracks the exact cell until the event.
Any number of ordinary extensions and jumps may intervene. -/
theorem LiveTarget.move (lt : LiveTarget w n a J f p s) (pq : p ≤ q) (qj : q ≤ J) :
    LiveTarget w n a J f q (moveTarget (bucket a) p q s) := by
  obtain ⟨ha, _, r, hr, rfl⟩ := lt
  refine ⟨ha, qj, r, hr, ?_⟩
  have h₁ := Nat.div_le_div_right (c := scale a) pq
  have h₂ := Nat.div_le_div_right (c := scale a) qj
  simp only [moveTarget, bandScale_bucket (show 0 < a by omega)]
  rw [ite_eq_left (by omega)]
  congr 2
  omega

/-- A source capable of overwriting this bucket would need a threshold
strictly heavier than `a`. No such threshold occurs in this open interval. -/
theorem near_no_overwrite {v' a' G' A' : Nat} (src : Threshold w n v a G A i)
    (cur : Threshold w n i D H C N) (upper : 3*D < 7*a)
    (hx : H < x) (xy : x < y) (yn : y < N) (_ev : Event w n y a J)
    (other : Threshold w n v' a' G' A' x) : bucket a' ≠ bucket a := by
  have ch := cur.ch
  have sizes := near_small src cur upper (by omega : C < x) (by omega)
  have large := other.double
  exact Nat.ne_of_lt (bucket_lt_of_double other.least.1.1 (by omega))

theorem LiveTarget.hit (lt : LiveTarget w n a J f y s) :
    jump w n a J y s = max 1 (f / quantum a * quantum a) := by
  obtain ⟨ha, yj, r, hr, rfl⟩ := lt
  have h := Nat.div_le_div_right (c := scale a) yj
  have dec := (rankOf_spec hr).2
  simp only [jump]
  rw [ite_eq_left (by omega), ite_eq_left dec]

/-- The actual jump never overtakes the common threshold. The unvisited
part of the interval after the jump has length strictly below `quantum a`. -/
theorem LiveTarget.residual (lt : LiveTarget w n a J (N-J) y s) (jn : J < N) :
    J + jump w n a J y s ≤ N ∧ N < J + jump w n a J y s + quantum a := by
  have := rounded_spec (a := a) (by omega : 0 < N-J)
  rw [lt.hit]
  omega

end Leftmost

import Geometry

/-!
# Long runs and unbordered squares in a periodic template

We work on a finite interval with period `D` and use a periodic word on
natural indices to compare different phases. All transfers carry explicit
bounds on the two square halves and, for extension endpoints, on the first
failed comparison.
-/

namespace Leftmost

variable {D a x y i j G H L c : Nat}

/-- The target of a source endpoint `G` after the current endpoint `H`. -/
def target (G H D : Nat) : Nat := G + ((H - G) / D + 1) * D

theorem target_spec (h : G ≤ H) (hd : 0 < D) :
    H < target G H D ∧ target G H D ≤ H + D ∧ target G H D % D = G % D := by
  have lo := Nat.lt_div_mul_add (a := H - G) hd
  have hi := Nat.mul_div_le (H - G) D
  rw [Nat.mul_comm] at hi
  refine ⟨?_, ?_, Nat.add_mul_mod_self_right _ _ _⟩ <;>
    unfold target <;> rw [Nat.succ_mul] <;> omega

namespace Template

/-- Congruence is preserved when translating positions by the same
possibly negative offset. -/
theorem translate_mod (he : x % D = y % D) (h : i + y = j + x) : i % D = j % D := by
  obtain ⟨k, l, hk⟩ := Nat.mod_eq_mod_iff.mp he
  exact Nat.mod_eq_mod_iff.mpr ⟨k, l, by omega⟩

theorem phase_unique (he : i % D = j % D) (h : i < j + D) (h' : j < i + D) : i = j := by
  obtain ⟨k, l, hk⟩ := Nat.mod_eq_mod_iff.mp he
  rcases Nat.lt_trichotomy k l with e | e | e
  · have := Nat.mul_le_mul_right D (show k + 1 ≤ l from e)
    rw [Nat.succ_mul] at this
    omega
  · subst k
    omega
  · have := Nat.mul_le_mul_right D (show l + 1 ≤ k from e)
    rw [Nat.succ_mul] at this
    omega

end Template

/-- A comparison endpoint in one period after `H` is exactly the target
when it has the phase of the source. -/
theorem eq_target (h : G ≤ H) (hd : 0 < D) (lo : H < i) (hi : i ≤ H + D)
    (he : i % D = G % D) : i = target G H D := by
  obtain ⟨l, r, e⟩ := target_spec h hd
  exact Template.phase_unique (he.trans e.symm) (by omega) (by omega)

/-- The target cell fits in the three displacement bits reserved by the scan. -/
theorem target_grid (h : G ≤ H) (hd : 0 < D) (near : 3 * D < 7 * a) (ha : a < 2 * L)
    (hc : H < c) (hg : c ≤ target G H D) :
    c / L ≤ target G H D / L ∧ target G H D / L - c / L ≤ 6 := by
  have hl : 0 < L := by omega
  have hi := (target_spec h hd).2.1
  have hb : target G H D / L < c / L + 6 := by
    apply (Nat.div_lt_iff_lt_mul hl).mpr
    have := Nat.lt_div_mul_add (a := c) hl
    rw [Nat.add_mul]
    omega
  exact ⟨Nat.div_le_div_right hg, by omega⟩

namespace Template

private theorem representative (hd : 0 < D) (hx : D ≤ x) (y : Nat) :
    ∃ z, x ≤ z ∧ z < x + D ∧ z % D = y % D := by
  have h := Nat.mod_lt y hd
  obtain ⟨hl, hr, he⟩ := target_spec (show y % D ≤ x - 1 by omega) hd
  exact ⟨target (y % D) (x - 1) D, by omega, by omega, he.trans (Nat.mod_mod _ _)⟩

universe u
variable {α : Type u} {w v : Nat → α} {l r s t : Nat}

/-- Equal, unbordered halves of length `a` on either side of `x`. -/
structure Square (w : Nat → α) (x a : Nat) : Prop where
  left : a ≤ x
  run : Run w (x-a) x a
  right : Unbordered w x a

/-- A final stretch of at least `a` matches and the mismatch terminating it. -/
structure Ending (w : Nat → α) (H a : Nat) : Prop where
  left : a ≤ H
  run : Run w (H-a) H a
  mismatch : w H ≠ w (H+a)

private theorem Square.copy (sq : Square w x a) (hy : a ≤ y)
    (eq : ∀ i j, x-a ≤ i → i < x+a → i+y = j+x → w i = v j) : Square v y a := by
  have hx := sq.left
  refine ⟨hy, ?_, ?_⟩
  · intro j lo hi
    let i := j + x - y
    have h : x-a ≤ i ∧ i < x ∧ i+y = j+x := by unfold i; omega
    exact (eq i j h.1 (by omega) h.2.2).symm.trans
      ((sq.run i h.1 h.2.1).trans (eq (i+a) (j+a) (by omega) (by omega) (by omega)))
  · intro e pos small run
    apply sq.right e pos small
    intro i lo hi
    let j := i + y - x
    have h : y ≤ j ∧ j < y+a-e ∧ i+y = j+x := by unfold j; omega
    exact (eq i j (by omega) (by omega) h.2.2).trans
      ((run j h.1 h.2.1).trans (eq (i+e) (j+e) (by omega) (by omega) (by omega)).symm)

private theorem Ending.copy (m : Ending w x a) (hy : a ≤ y)
    (eq : ∀ i j, x-a ≤ i → i ≤ x+a → i+y = j+x → w i = v j) : Ending v y a := by
  have hx := m.left
  refine ⟨hy, ?_, ?_⟩
  · intro j lo hi
    let i := j + x - y
    have h : x-a ≤ i ∧ i < x ∧ i+y = j+x := by unfold i; omega
    exact (eq i j h.1 (by omega) h.2.2).symm.trans
      ((m.run i h.1 h.2.1).trans (eq (i+a) (j+a) (by omega) (by omega) (by omega)))
  · intro h
    exact m.mismatch ((eq x y (by omega) (by omega) (by omega)).trans
      (h.trans (eq (x+a) (y+a) (by omega) (by omega) (by omega)).symm))

def Periodic (v : Nat → α) (D : Nat) : Prop :=
  ∀ ⦃i j⦄, i % D = j % D → v i = v j

private theorem Square.move (sq : Square v x a) (h : Periodic v D)
    (hy : a ≤ y) (he : x % D = y % D) : Square v y a :=
  sq.copy hy fun _ _ _ _ e => h (translate_mod he e)

private theorem Ending.move (m : Ending v x a) (h : Periodic v D)
    (hy : a ≤ y) (he : x % D = y % D) : Ending v y a :=
  m.copy hy fun _ _ _ _ e => h (translate_mod he e)

private def tile (w : Nat → α) (l D : Nat) : Nat → α := fun i => w (l + i % D)

private theorem tile_periodic (w : Nat → α) (l D : Nat) : Periodic (tile w l D) D := by
  intro i j e
  simp only [tile, e]

private theorem tile_eq (hp : Run w l r D) (hd : 0 < D) (lo : l ≤ t) (hi : t < r+D) :
    w t = tile w l D (t-l) := by
  unfold tile
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases e : t < l+D
    · rw [Nat.mod_eq_of_lt (show t-l < D by omega), Nat.add_sub_of_le lo]
    · have h := hp (t-D) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega : D ≤ t)] at h
      rw [Nat.mod_eq_sub_mod (show D ≤ t-l by omega),
        show t-l-D = t-D-l by omega]
      exact h.symm.trans (ih (t-D) (by omega) (by omega) (by omega))

private theorem Square.tile (sq : Square w x a) (hp : Run w l r D) (hd : 0 < D)
    (lo : l+a ≤ x) (hi : x+a ≤ r+D) : Square (tile w l D) (x-l) a := by
  refine sq.copy (by omega) ?_
  intro i j hl hr e
  rw [show j = i-l by omega]
  exact tile_eq hp hd (by omega) (by omega)

private theorem Ending.tile (m : Ending w x a) (hp : Run w l r D) (hd : 0 < D)
    (lo : l+a ≤ x) (hi : x+a < r+D) : Ending (tile w l D) (x-l) a := by
  refine m.copy (by omega) ?_
  intro i j hl hr e
  rw [show j = i-l by omega]
  exact tile_eq hp hd (by omega) (by omega)

/-- Reusable blocks of equal phase inside a finite periodic interval. -/
theorem phase_block (hp : Run w l r D) (hd : 0 < D)
    (lo : l ≤ x) (hi : x+a ≤ r+D) (lo' : l ≤ y) (hi' : y+a ≤ r+D)
    (he : x % D = y % D) : ∀ t, t < a → w (x+t) = w (y+t) := by
  intro t ht
  rw [tile_eq hp hd (by omega : l ≤ x+t) (by omega),
      tile_eq hp hd (by omega : l ≤ y+t) (by omega)]
  exact tile_periodic w l D (translate_mod he (by omega))

/-- The `AAB` separator cannot be empty. If the period were `2a`,
the length-`D` block at `i` would itself have period `a`. -/
theorem strict_double (sq : Square w x a) (ha : 0 < a)
    (lo : x ≤ i) (hi : i < x+a) (hl : D ≤ i) (hh : 2*a ≤ D)
    (run : Run w (i-D) i D) (un : Unbordered w i D) : 2*a < D := by
  apply Nat.lt_of_le_of_ne hh
  intro h
  apply un a ha (by omega)
  intro t h₁ h₂
  have e := run (t-a) (by omega) (by omega)
  rw [show t-a+D = t+a by omega] at e
  by_cases ht : t < x+a
  · have f := sq.run (t-a) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : a ≤ t)] at f
    exact f.symm.trans e
  · have f := sq.run (t-D) (by omega) (by omega)
    have g := run (t-D) (by omega) (by omega)
    rw [show t-D+a = t-a by omega] at f
    rw [Nat.sub_add_cancel (by omega : D ≤ t)] at g
    exact g.symm.trans (f.trans e)

/-! ## The forced phase of the endpoint (Lemma 4.1) -/

/-- The right `A` at `x` is repeated as the left `A` of the next pair. -/
private theorem next_A (sq : Square v x a) (p : Periodic v D) (hd : a ≤ D)
    (lo : x ≤ t) (hi : t < x+a) : v t = v (t+(D-a)) := by
  have hx := sq.left
  have e := sq.run (t-a) (by omega) (by omega)
  rw [show t-a+a = t by omega] at e
  have m : v (t-a) = v (t-a+D) := p (Nat.add_mod_right _ _).symm
  rw [show t-a+D = t+(D-a) by omega] at m
  exact e.symm.trans m

/-- An `s`-square centred in the closed separator would identify a
nonempty proper suffix of `A` with a prefix of the next copy. -/
private theorem in_separator (sq : Square v x a) (p : Periodic v D)
    (lower : D < 2*a+s) (upper : a+s < D) (run : Run v (y-s) y s)
    (lo : x+a ≤ y) (hi : y+a ≤ x+D) : False := by
  apply sq.right (D-a-s) (by omega) (by omega)
  intro t ht hu
  have e := run (t+(D-a-s)) (by omega) (by omega)
  rw [show t+(D-a-s)+s = t+(D-a) by omega] at e
  exact (next_A sq p (by omega) ht (by omega)).trans e.symm

private theorem end_bound (sq : Square v x a) (p : Periodic v D)
    (lower : 2*a < D) (upper : D < 3*a) (m : Ending v H a)
    (hi : H < x+D) : H < x+a := by
  have nxt := sq.move p (show a ≤ x+D by omega) (Nat.add_mod_right x D).symm
  have h : H+a < x+D := by
    apply Nat.lt_of_not_ge
    intro he
    exact m.mismatch (nxt.run H (by omega) hi)
  exact Nat.lt_of_not_ge (fun h' => in_separator sq p (by omega) (by omega) m.run h'
    (Nat.le_of_lt h))

/-- In a periodic template, every run of at least `a` successful comparisons
at distance `a` ends in the same phase. A run need only be maximal on the right. -/
theorem periodic_endpoints (sq : Square v x a) (p : Periodic v D)
    (lower : 2*a < D) (upper : D < 3*a) (m : Ending v H a) (m' : Ending v G a) :
    H % D = G % D := by
  have hd : 0 < D := by omega
  have nxt := sq.move p (show a ≤ x+D by omega) (Nat.add_mod_right x D).symm
  have normalize : ∀ t, Ending v t a →
      ∃ z, x+D ≤ z ∧ z < x+D+a ∧ Ending v z a ∧ z % D = t % D := by
    intro t ht
    obtain ⟨z, h₁, h₂, e⟩ := representative hd (show D ≤ x+D by omega) t
    have hz := ht.move p (by omega : a ≤ z) e.symm
    exact ⟨z, h₁, end_bound nxt p lower upper hz h₂, hz, e⟩
  obtain ⟨i, il, ir, mi, ei⟩ := normalize H m
  obtain ⟨j, jl, jr, mj, ej⟩ := normalize G m'
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact False.elim (mi.mismatch (mj.run i (by omega) h))
  · subst i
    exact ei.symm.trans ej
  · exact False.elim (mj.mismatch (mi.run j (by omega) h))

/-- Finite-interval form. The mismatch comparisons at both endpoints are
required to lie wholly inside the periodic region `[l,r+D)`. -/
theorem long_runs (hp : Run w l r D) (lower : 2*a < D) (upper : D < 3*a)
    (sq : Square w x a) (xl : l+a ≤ x) (xr : x+a ≤ r+D)
    (m : Ending w H a) (hl : l+a ≤ H) (hr : H+a < r+D)
    (m' : Ending w G a) (gl : l+a ≤ G) (gr : G+a < r+D) :
    H % D = G % D := by
  have hd : 0 < D := by omega
  have he := periodic_endpoints (sq.tile hp hd xl xr) (tile_periodic w l D)
    lower upper (m.tile hp hd hl hr) (m'.tile hp hd gl gr)
  exact translate_mod he (by omega)

/-! ## The short-period bound inside an AAB template -/

/-- If the smaller square fits between two centres separated by `D`,
its halves cannot overlap their copies at distance `D-a`. -/
private theorem between_centres (sq : Square v x a) (p : Periodic v D)
    (sy : Square v y s) (lower : D < a+2*s) (upper : a+s < D)
    (lo : x+s ≤ y) (hi : y+s ≤ x+D) : False := by
  apply sy.right (D-a-s) (by omega) (by omega)
  intro t ht hu
  have e := sy.run (t-s) (by omega) (by omega)
  have f := next_A sq p (by omega) (by omega : x ≤ t-s) (by omega)
  rw [show t-s+s = t by omega] at e
  rw [show t-s+(D-a) = t+(D-a-s) by omega] at f
  exact e.symm.trans f

private theorem crossing_pair (sx : Square v x a) (sy : Square v y s)
    (xy : x ≤ y) (ha : y < x+a) (hs : y < x+s)
    (lb : a < 2*s) (ub : s < 2*a) : s = a := by
  have r₁ : x+a ≤ x+y+a+s := by omega
  have r₂ : y+s ≤ x+y+a+s := by omega
  have m₁ := sx.right.least (by omega) sx.left r₁ sx.run
  have m₂ := sy.right.least (by omega) sy.left r₂ sy.run
  by_cases e : x = y
  · subst y
    exact m₂.unique m₁
  apply Classical.byContradiction
  intro ne
  have := gap m₁ sx.left r₁ m₂ (by omega) ha hs ne
  omega

private theorem one_period (sq : Square v x a) (p : Periodic v D)
    (lower : 2*a < D) (upper : 3*D < 7*a)
    (sy : Square v y s) (small : a+s < D) (lo : x ≤ y) (hi : y < x+D) :
    s = a ∨ 3*s < 2*a := by
  by_cases hs : 3*s < 2*a
  · exact .inr hs
  left
  -- A square crossing either adjacent centre has the same size by the gap lemma.
  by_cases h : y < x+a ∧ y < x+s
  · exact crossing_pair sq sy lo h.1 h.2 (by omega) (by omega)
  by_cases h' : x+D < y+a ∧ x+D < y+s
  · have nxt := sq.move p (show a ≤ x+D by omega) (Nat.add_mod_right x D).symm
    exact (crossing_pair sy nxt (by omega) h'.2 h'.1 (by omega) (by omega)).symm
  -- Otherwise the cut is in the separator or the square fits between centres.
  exfalso
  by_cases sep : x+a ≤ y ∧ y+a ≤ x+D
  · exact in_separator sq p (by omega) small sy.run sep.1 sep.2
  exact between_centres sq p sy (by omega) small (by omega) (by omega)

/-- The AAB subclaim in the proof of Kosolobov's Lemma 11.
Here `D = 2*a + b` with `0 < 3*b < a`, and `s < a + b`. -/
theorem periodic_square (sq : Square v x a) (p : Periodic v D)
    (lower : 2*a < D) (upper : 3*D < 7*a) (sy : Square v y s) (small : a+s < D) :
    s = a ∨ 3*s < 2*a := by
  have nxt := sq.move p (show a ≤ x+D by omega) (Nat.add_mod_right x D).symm
  obtain ⟨z, h₁, h₂, e⟩ := representative (by omega : 0 < D) (show D ≤ x+D by omega) y
  exact one_period nxt p lower upper (sy.move p (by omega : s ≤ z) e.symm) small h₁ h₂

/-- The subclaim applies to any two complete squares inside the finite
periodic interval, with no assumptions on the letters outside it. -/
theorem short_square (hp : Run w l r D) (lower : 2*a < D) (upper : 3*D < 7*a)
    (sq : Square w x a) (xl : l+a ≤ x) (xr : x+a ≤ r+D)
    (sy : Square w y s) (yl : l+s ≤ y) (yr : y+s ≤ r+D) (small : a+s < D) :
    s = a ∨ 3*s < 2*a := by
  have hd : 0 < D := by omega
  exact periodic_square (sq.tile hp hd xl xr) (tile_periodic w l D)
    lower upper (sy.tile hp hd yl yr) small

end Template

/-- The target and source blocks match whenever the target fits. This
argument does not require a later weight-`a` event actually to occur. -/
theorem target_block {α : Type u} {w : Nat → α} (hp : Run w (i-D) H D)
    (lo : i-D ≤ G) (hi : G ≤ H) (hd : 0 < D)
    (fit : target G H D + a ≤ H+D) :
    ∀ t, t < a → w (G+t) = w (target G H D+t) := by
  obtain ⟨e, _, eq⟩ := target_spec hi hd
  exact Template.phase_block hp hd lo (by omega) (by omega) fit eq.symm

end Leftmost

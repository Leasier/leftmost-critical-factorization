import Template
import Threshold

/-!
# Near-doubling reuse

For two successive threshold scales `a,D` in the near-doubling range, every
later event of weight `a` before the next threshold has a prescribed endpoint
and the same terminal block as the source. The proof includes cuts that the
scan may skip, so it can also establish the uniqueness of a visited event.
-/

namespace Leftmost

universe u
variable {α : Type u} {w : Nat → α}
variable {n v a G A i D H C N x y J K B M : Nat}

private theorem terminal_run (ev : Event w n x a J) : Template.Ending w J a := by
  have lo := ev.left
  have hi := ev.start
  exact ⟨by omega, fun t h ht => ev.run t (by omega) ht, ev.mismatch⟩

private theorem full_square (h : Least (Local w n x) a) (hl : a ≤ x) (hr : x+a ≤ n) :
    Template.Square w x a :=
  ⟨hl, fun t lo ht => h.1.2 t lo ht (by omega), unbordered_right h hr⟩

variable [DecidableEq α]

private theorem central_square (src : Threshold w n v a G A i) : Template.Square w A a := by
  have hv := src.left
  have h₁ := src.cx
  have h₂ := src.ch
  have h₃ := src.stop
  exact full_square src.atC (by omega) (by omega)

private theorem double_lower (src : Threshold w n v a G A i)
    (cur : Threshold w n i D H C N) : 2*a ≤ D := by
  have hn := cur.stop
  have e := (mu_spec w (by omega) i).unique cur.least
  exact e ▸ src.double

/-- Creation of a target is always sound when the block fits. The proof
uses only threshold doubling, so it does not assume that a hit will occur. -/
theorem target_sound (src : Threshold w n v a G A i)
    (cur : Threshold w n i D H C N) (fit : target G H D + a ≤ H+D) :
    ∀ t, t < a → w (G+t) = w (target G H D+t) := by
  have hlo := double_lower src cur
  have ca := src.ch
  have gi := src.hn
  have ia := src.nc
  have ih := cur.start
  have d := cur.weight
  exact target_block cur.run (by omega) (by omega) (by omega) fit

/-- The separator `b = D-2a` is positive. -/
theorem near_strict (src : Threshold w n v a G A i)
    (cur : Threshold w n i D H C N) : 2*a < D := by
  have ca := src.ch
  have gi := src.hn
  have ih := cur.start
  have hn := cur.stop
  exact Template.strict_double (central_square src) src.least.1.1 (by omega) src.nc
    cur.left (double_lower src cur) (fun t lo ht => cur.run t lo (by omega))
    (unbordered_right cur.least (by omega))

/-- Apply the AAB subclaim on the entire open interval `(C,N)`. -/
theorem near_small (src : Threshold w n v a G A i)
    (cur : Threshold w n i D H C N) (upper : 3*D < 7*a)
    (cy : C < y) (yn : y < N) : mu w n y = a ∨ 3*mu w n y < 2*a := by
  have a₁ := src.weight
  by_cases hy : 1 < mu w n y
  · have lower := near_strict src cur
    have ch := cur.ch
    have ic := cur.cx
    have di := cur.left
    have ca := src.ch
    have gi := src.hn
    have ia := src.nc
    have hn := cur.stop
    have size := cur.small y cy yn hy
    have fit := cur.contained y cy yn
    have sq := full_square (mu_spec w (by omega : 0 < n) y) (by omega) (by omega)
    exact Template.short_square cur.run lower upper (central_square src)
      (by omega) (by omega) sq (by omega) (by omega) (by omega)
  · exact .inr (by omega)

/-- A cut of weight `a` cannot have its threshold before `N`, since
that would produce another weight at least `2a` inside the template.
Its ordinary extension cannot cross `N` either. -/
private theorem common_threshold (src : Threshold w n v a G A i)
    (cur : Threshold w n i D H C N) (upper : 3*D < 7*a)
    (cy : C < y) (yn : y < N) (th : Threshold w n y a J B M) :
    M = N := by
  have lower := near_strict src cur
  have large := cur.double
  have h1 := src.weight
  have hj : J < N := by
    apply Nat.lt_of_not_ge
    intro h
    have hn := cur.stop
    have := (mu_spec w (by omega) N).2 a (th.toEvent.localAt (by omega) h)
    omega
  have hmn := th.first.2 N ⟨hj, by omega⟩
  apply Nat.le_antisymm hmn
  apply Nat.le_of_not_gt
  intro hm
  have yj := th.start
  have jm := th.hn
  have big := th.double
  have := near_small src cur upper (by omega : C < M) hm
  omega

/-- Two cuts of weight `a` on the same side of the common threshold
belong to one comparison run. -/
private theorem same_endpoint {B' : Nat} (th : Threshold w n x a K B' N)
    (ev : Event w n y a J) (xy : x ≤ y) (yn : y < N) : K = J := by
  have hn := ev.stop
  have ey := (mu_spec w (by omega) y).unique ev.least
  have yk : y ≤ K := by
    apply Nat.le_of_not_gt
    intro h
    have bk := th.ch
    have := th.below y (by omega) yn
    omega
  rcases Nat.lt_trichotomy K J with h | h | h
  · exact False.elim (th.mismatch (ev.run K (by omega) h))
  · exact h
  · have yj := ev.start
    exact False.elim (ev.mismatch (th.run J (by omega) h))

/-- Move back to a weight-`a` cut that crosses `C`. Its extension
must leave a mismatch inside the unbordered right half at `C`. -/
private theorem reuse_fit (src : Threshold w n v a G A i)
    (cur : Threshold w n i D H C N) (upper : 3*D < 7*a)
    (cy : C < y) (yn : y < N) (ev : Event w n y a J) :
    J+a < C+D := by
  have lower := near_strict src cur
  have hl := cur.left
  have ic := cur.cx
  have ch := cur.ch
  have nc := cur.nc
  have hn := cur.stop
  have a₁ := src.weight
  have ey := (mu_spec w (by omega) y).unique ev.least
  obtain ⟨x, cx, xy, across, ge⟩ := crossing w (by omega : 0 < n) cy (by omega) (by omega)
  have ex : mu w n x = a := by
    have := near_small src cur upper cx (by omega)
    omega
  have mx : Least (Local w n x) a := ex ▸ mu_spec w (by omega) x
  have large := cur.double
  obtain ⟨K, B', M', th, _⟩ := exists_threshold a₁ mx (by omega)
    (by omega : x < N) (by omega) (by omega)
  have eqN := common_threshold src cur upper cx (by omega) th
  subst M'
  have eqJ := same_endpoint th ev xy yn
  subst K
  apply Nat.lt_of_not_ge
  intro cover
  apply unbordered_right cur.atC (by omega) a (by omega) (by omega)
  exact fun t lo hi => th.run t (by omega) (by omega)

/-- The forced phase, including the mismatch inside the periodic template. -/
theorem reuse_phase (src : Threshold w n v a G A i)
    (cur : Threshold w n i D H C N) (upper : 3*D < 7*a)
    (cy : C < y) (yn : y < N) (ev : Event w n y a J) :
    J+a < C+D ∧ J % D = G % D := by
  have lower := near_strict src cur
  have fit := reuse_fit src cur upper cy yn ev
  have ca := src.ch
  have gi := src.hn
  have ia := src.nc
  have di := cur.left
  have ic := cur.cx
  have ch := cur.ch
  have yj := ev.start
  exact ⟨fit, Template.long_runs cur.run lower (by omega) (central_square src)
    (by omega) (by omega) (terminal_run ev) (by omega) (by omega)
    (terminal_run src.toEvent) (by omega) (by omega)⟩

/-- The near-doubling facts used by the scan. `small` and `same`
hold even on cuts between `C` and the extension endpoint `H`. -/
structure NearReuse (w : Nat → α) (n a G D H C N : Nat) : Prop where
  strict : 2*a < D
  small : ∀ y, C < y → y < N → mu w n y = a ∨ 3 * mu w n y < 2*a
  same : ∀ ⦃y J B M⦄, C < y → y < N → Threshold w n y a J B M → M = N
  hit : ∀ ⦃y J B M⦄, H < y → y < N → Threshold w n y a J B M →
    J = target G H D ∧ J+a < C+D ∧ M = N ∧ ∀ t, t < a → w (G+t) = w (J+t)

/-- Lemma 4.2, in a form that also identifies the exact target
generated by the scan at `i`. -/
theorem near_reuse (src : Threshold w n v a G A i)
    (cur : Threshold w n i D H C N) (upper : 3*D < 7*a) :
    NearReuse w n a G D H C N := by
  refine ⟨near_strict src cur, fun _ => near_small src cur upper,
    fun _ _ _ _ => common_threshold src cur upper, ?_⟩
  intro y J B M hy yn th
  have gi := src.hn
  have ih := cur.start
  have ch := cur.ch
  have yj := th.start
  have pos := cur.weight
  have cy := Nat.lt_of_le_of_lt ch hy
  obtain ⟨fit, phase⟩ := reuse_phase src cur upper cy yn th.toEvent
  have et := eq_target (by omega : G ≤ H) (by omega) (by omega) (by omega) phase
  refine ⟨et, fit, common_threshold src cur upper cy yn th, ?_⟩
  subst J
  exact target_sound src cur (by omega)

/-- If the scan advances beyond the first event's endpoint, it cannot
visit a second weight-`a` event in this tail. -/
theorem NearReuse.unique_visit (nr : NearReuse w n a G D H C N)
    (hx : H < x) (xn : x < N) (ex : Event w n x a J)
    (hy : H < y) (yn : y < N) (ey : Event w n y a K) : y ≤ J := by
  have e := (nr.hit hx xn ex.threshold).1
  have f := (nr.hit hy yn ey.threshold).1
  have := ey.start
  omega

end Leftmost

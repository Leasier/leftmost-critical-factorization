import Geometry

/-!
# Extension and threshold doubling

The endpoint `H` is computed by extending the successful comparisons.
The mathematical functions `lastFull` and `reach` describe cuts in the
proof and are not needed by the packed scan.
-/

namespace Leftmost
universe u
variable {α : Type u} [DecidableEq α] {w : Nat → α}
variable {n x d H C N i b : Nat}

def extend (w : Nat → α) (n x d : Nat) :=
  seek (fun t => w t ≠ w (t+d)) x (n-d-x)

theorem extension (hd : Local w n x d) (hx : x < b) (hb : b ≤ n) (hlarge : d < mu w n b) :
    let H := extend w n x d
    x ≤ H ∧ H < b ∧ H+d < n ∧ Run w (x-d) H d ∧ w H ≠ w (H+d) := by
  have later : ¬ Local w n b d := fun hl =>
    Nat.not_le_of_gt hlarge ((mu_spec w (by omega) b).2 d hl)
  have room : x+d < n := Nat.lt_of_not_ge (fun h => later (hd.later h (by omega)))
  let H := extend w n x d
  have bounds : x ≤ H ∧ H ≤ x+(n-d-x) ∧
      (H < x+(n-d-x) → w H ≠ w (H+d)) ∧
      ∀ t, x ≤ t → t < H → ¬ w t ≠ w (t+d) :=
    seek_spec (fun t => w t ≠ w (t+d)) x (n-d-x)
  obtain ⟨lo, hi, bad, ok⟩ := bounds
  have run : Run w (x-d) H d := by
    intro i hl hr
    rcases Nat.lt_or_ge i x with h | h
    · exact hd.2 i hl h (by omega)
    · exact Classical.byContradiction (ok i h hr)
  have before : H < b := by
    apply Nat.lt_of_not_ge
    intro h
    exact later (run.localAt hd.1 (by omega) h)
  have stop : H+d < n := by
    apply Nat.lt_of_not_ge
    intro h
    have last : Local w n H d := run.localAt hd.1 (by omega) (Nat.le_refl _)
    exact later (last.later h (by omega))
  exact ⟨lo, before, stop, run, bad (by omega)⟩

theorem event_of_large (h1 : 1 < d) (hd : Least (Local w n x) d) (hl : d ≤ x)
    (hx : x < b) (hb : b ≤ n) (hlarge : d < mu w n b) :
    Event w n x d (extend w n x d) := by
  obtain ⟨start, _, stop, run, bad⟩ := extension hd.1 hx hb hlarge
  exact ⟨h1, hd, hl, start, stop, run, bad⟩

def lastFull (w : Nat → α) (n x d H : Nat) :=
  lastWhere (fun i => x ≤ i ∧ mu w n i = d) H

def reach (w : Nat → α) (n d H : Nat) :=
  seek (fun y => d ≤ mu w n y) (H+1) (n-H)

/-- The last complete minimum-period square is precisely the last cut
with an unbordered right half in the extension interval. -/
theorem Event.last_square (ev : Event w n x d H) :
    let C := lastFull w n x d H
    x ≤ C ∧ C ≤ H ∧ Least (Local w n C) d ∧
      ∀ y, C < y → y ≤ H → mu w n y < d := by
  have hs := ev.stop
  have hn : 0 < n := by omega
  let C := lastFull w n x d H
  have spec : C ≤ H ∧ (x ≤ C ∧ mu w n C = d) ∧
      ∀ t, t ≤ H → (x ≤ t ∧ mu w n t = d) → t ≤ C :=
    lastWhere_spec (fun i => x ≤ i ∧ mu w n i = d) H
      ⟨x, ev.start, Nat.le_refl _, (mu_spec w hn x).unique ev.least⟩
  obtain ⟨ch, ⟨cx, eq⟩, last⟩ := spec
  have cm : Least (Local w n C) d := eq ▸ mu_spec w hn C
  refine ⟨cx, ch, cm, ?_⟩
  intro y hy yh
  have xy : x ≤ y := Nat.le_trans cx (Nat.le_of_lt hy)
  have hle := (mu_spec w hn y).2 d (ev.localAt xy yh)
  exact Nat.lt_of_le_of_ne hle (fun e => Nat.not_le_of_gt hy (last y yh ⟨xy, e⟩))

theorem Event.last_unbordered (ev : Event w n x d H) :
    let C := lastFull w n x d H
    Unbordered w C d ∧ ∀ i, x ≤ i → i ≤ H → Unbordered w i d → i ≤ C := by
  have stop := ev.stop
  have left := ev.left
  obtain ⟨_, ch, cm, last⟩ := ev.last_square
  refine ⟨unbordered_right cm (by omega), ?_⟩
  intro i xi ih hu
  apply Nat.le_of_not_gt
  intro ci
  have m := hu.least ev.least.1.1 (by omega) (n := n) (by omega)
    (fun t h ht => ev.run t (by omega) (by omega))
  have := (mu_spec w (by omega) i).unique m
  exact Nat.ne_of_lt (last i ci ih) this

/-- Lemma 3.3. This construction works for every event with a mismatch.
A later critical cut is only needed to bound the threshold by the answer. -/
theorem Event.threshold (ev : Event w n x d H) :
    Threshold w n x d H (lastFull w n x d H) (reach w n d H) := by
  let C := lastFull w n x d H
  let N := reach w n d H
  have h1 := ev.weight
  have hl := ev.left
  have stop := ev.stop
  have hn : 0 < n := by omega
  have last : x ≤ C ∧ C ≤ H ∧ Least (Local w n C) d ∧
      ∀ y, C < y → y ≤ H → mu w n y < d := ev.last_square
  obtain ⟨cx, ch, cm, htail⟩ := last
  have hu := unbordered_right cm (by omega)
  obtain ⟨z, cz, zc, large, _⟩ := hu.barrier (n := n) h1 (by omega)
  have hz : H < z := Nat.lt_of_not_ge (fun h => Nat.not_le_of_gt (htail z cz h) large)
  have first : Least (fun y => H+1 ≤ y ∧ d ≤ mu w n y) N :=
    seek_least (fun y => d ≤ mu w n y) (H+1) (n-H) ⟨z, hz, by omega, large⟩
  have hn' : H < N := first.1.1
  have nd := first.1.2
  have nz := first.2 z ⟨hz, large⟩
  have nc : N < C+d := by omega
  have below : ∀ y, C < y → y < N → mu w n y < d := by
    intro y cy yn
    rcases Nat.lt_or_ge H y with hy | hy
    · exact Nat.lt_of_not_ge (fun big => Nat.not_le_of_gt yn (first.2 y ⟨hy, big⟩))
    · exact htail y cy hy
  have double : 2*d ≤ mu w n N := by
    -- The failed comparison at H belongs to the window of distance d at N.
    have ne : mu w n N ≠ d := by
      intro e
      have hnd : Local w n N d := e ▸ (mu_spec w hn N).1
      exact ev.mismatch (hnd.2 H (by omega) hn' stop)
    have := gap cm (by omega) (by omega) (mu_spec w hn N)
      (by omega) nc (by omega) ne
    omega
  refine ⟨ev, cx, ch, hn', nc, cm, double, ?_, below, ?_⟩
  · intro y cy yn he
    obtain ⟨t, ct, ty, hit, ge⟩ := crossing w hn cy (by omega) he
    have small := below t ct (by omega)
    have := gap cm (by omega) (by omega) (mu_spec w hn t)
      ct (by omega) hit (Nat.ne_of_lt small)
    omega
  · intro y cy yn
    have := containment cm h1 (by omega) (by omega) cy (by omega)
      (fun t ct ty => below t ct (by omega))
    omega

/-- Equality in the doubling bound is impossible, even if the
threshold is the final cut and its right half would be truncated.
The comparison at `H-d` for distance `2*d` would undo the mismatch. -/
theorem Threshold.strict_double (th : Threshold w n x d H C N) :
    2*d < mu w n N := by
  have lower := th.double
  have left := th.left
  have start := th.start
  have stop := th.stop
  have hn := th.hn
  have nc := th.nc
  have ch := th.ch
  apply Nat.lt_of_not_ge
  intro upper
  have h : Local w n N (2*d) := (show mu w n N = 2*d by omega) ▸ (mu_spec w (by omega) N).1
  have a := th.run (H-d) (by omega) (by omega)
  have b := h.2 (H-d) (by omega) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at a
  rw [show H-d + 2*d = H+d by omega] at b
  exact th.mismatch (a.symm.trans b)

theorem Threshold.first (th : Threshold w n x d H C N) :
    Least (fun y => H < y ∧ d ≤ mu w n y) N := by
  refine ⟨⟨th.hn, Nat.le_trans (by omega) th.double⟩, ?_⟩
  rintro y ⟨hy, hd⟩
  have ch := th.ch
  exact Nat.le_of_not_gt (fun yn => Nat.not_le_of_gt (th.below y (by omega) yn) hd)

theorem exists_threshold (h1 : 1 < d) (hd : Least (Local w n x) d) (hl : d ≤ x)
    (hx : x < b) (hb : b ≤ n) (hlarge : d < mu w n b) :
    ∃ H C N, Threshold w n x d H C N ∧ N ≤ b := by
  have th := (event_of_large h1 hd hl hx hb hlarge).threshold
  exact ⟨_, _, _, th, th.first.2 b
    ⟨(extension hd.1 hx hb hlarge).2.1, Nat.le_of_lt hlarge⟩⟩

end Leftmost

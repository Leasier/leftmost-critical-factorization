import PackedScan

/-!
# Thresholds on the actual packed execution

The cut-indexed history lets us carry a record across both ordinary steps
and skipped cuts. We first track a pending source up to its threshold. We
then track the target it creates up to any later event requiring reuse.
This discharges all premises of the abstract amortization for this scan.
-/

namespace Leftmost

universe u
variable {α : Type u} [DecidableEq α] {w : Nat → α}
variable {n p r x i a G A D H C N y J t : Nat}

theorem Problem.past_endpoint (pr : Problem w n p r) (xy : x < y) (yr : y ≤ r)
    (vx : visited w n p x) (vy : visited w n p y) : endpointAt w n x < y :=
  Nat.lt_of_lt_of_le (pr.visit_step (by omega : x < r) vx).1.progress (pr.after xy yr vy)

/-- A positive event has a threshold at or before the least critical cut. -/
theorem Problem.threshold_le (pr : Problem w n p r) (xr : x < r) (pos : 0 < weightAt w n p x) :
    thresholdAt w n x ≤ r := by
  have th := (pr.active xr pos).threshold
  have h := (pr.visit_step xr (weight_pos.mp pos).1).1
  have endBefore := Nat.lt_of_lt_of_le h.progress (pr.invariant (show x+1 ≤ r from xr)).1.bound
  apply th.first.2
  exact ⟨endBefore, by rw [pr.answer, ← weight_eq pos]; exact pr.weight_bound x xr⟩

/-- The inserted field is still physically present, and the current pointer
never passes its threshold. This includes the case of an immediate hit. -/
theorem Problem.pending_until (pr : Problem w n p r) (xr : x < r) (pos : 0 < weightAt w n p x)
    (xt : x < t) (tn : t ≤ thresholdAt w n x) :
    endpointAt w n x < (history w n p t).cut ∧
    (history w n p t).cut ≤ thresholdAt w n x ∧
    (slotsAt w n p t (bucket (mu w n x))).pending = record w n (mu w n x) (endpointAt w n x) := by
  obtain ⟨vx, large⟩ := weight_pos.mp pos
  have th := (pr.active xr pos).threshold
  have nr := pr.threshold_le xr pos
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases eq : x = t
    · subst t
      obtain ⟨h, update⟩ := pr.visit_step xr vx
      rw [update]
      exact ⟨h.progress, h.limited large, updated_push large⟩
    obtain ⟨lo, hi, keep⟩ := ih (by omega) (by omega)
    by_cases vt : visited w n p t
    · have cut : (history w n p t).cut = t := vt
      rw [cut] at lo hi
      obtain ⟨h, update⟩ := pr.visit_step (by omega : t < r) vt
      have high := bucket_lt_of_double h.least.1.1 (th.before lo tn)
      rw [update, updated_high high]
      have start := h.start
      have next := h.progress
      exact ⟨by omega, (h.survives th lo hi high).1, keep⟩
    · unfold slotsAt at *
      rw [skip_history vt]
      exact ⟨lo, hi, keep⟩

theorem Problem.threshold_visited (pr : Problem w n p r) (xr : x < r)
    (pos : 0 < weightAt w n p x) : visited w n p (thresholdAt w n x) := by
  have th := (pr.active xr pos).threshold
  have xn : x < thresholdAt w n x := Nat.lt_of_le_of_lt th.start th.hn
  have kept := pr.pending_until xr pos xn (Nat.le_refl _)
  exact Nat.le_antisymm kept.2.1 (pr.invariant (pr.threshold_le xr pos)).2

theorem Problem.double (pr : Problem w n p r) (xr : x < r) (pos : 0 < weightAt w n p x) :
    2*weightAt w n p x ≤ weightAt w n p (thresholdAt w n x) := by
  have th := (pr.active xr pos).threshold
  have dbl : 2*mu w n x ≤ mu w n (thresholdAt w n x) := th.double
  have big := th.weight
  have vp := pr.threshold_visited xr pos
  rw [weight_eq pos, weight_eq (weight_pos.mpr ⟨vp, by omega⟩)]
  exact dbl

theorem Problem.select (pr : Problem w n p r) (xr : x < r) (pos : 0 < weightAt w n p x)
    (near : 3*weightAt w n p (thresholdAt w n x) < 7*weightAt w n p x) :
    let i := thresholdAt w n x
    source w n i (mu w n i) (slotsAt w n p i) = some (mu w n x, endpointAt w n x) := by
  have th := (pr.active xr pos).threshold
  have xn : x < thresholdAt w n x := Nat.lt_of_le_of_lt th.start th.hn
  have vp := pr.threshold_visited xr pos
  have ok := pr.visit_records (pr.threshold_le xr pos) vp
  have recEq := (pr.pending_until xr pos xn (Nat.le_refl _)).2.2
  have dbl := pr.double xr pos
  rw [weight_eq (show 0 < weightAt w n p (thresholdAt w n x) by omega), weight_eq pos] at near
  exact ok.pending.select th (mu_spec w pr.positive _) recEq near

/-- No intervening installation can replace the bucket used for reuse.
All other installations leave exactly the ordinary displacement update. -/
theorem saved_move {s : Slots} {q : Nat} (ok : PendingOK w n t s)
    (h : Advance w n t (mu w n t) (endpointAt w n t) q)
    (src : Threshold w n x a G A i) (cur : Threshold w n i D H C N)
    (near : 3*D < 7*a) (ht : H < t) (ty : t < y) (yn : y < N) (ev : Event w n y a J) :
    (updated w n t (mu w n t) (endpointAt w n t) q s (bucket a)).saved =
      moveTarget (bucket a) t q (s (bucket a)).saved := by
  simp only [updated, change, install]
  cases hs : source w n t (mu w n t) s with
  | none => rfl
  | some pair =>
    obtain ⟨d, K⟩ := pair
    obtain ⟨_, _, other, _⟩ := ok.source_sound h.least hs
    have diff := near_no_overwrite src cur near ht ty yn ev other
    dsimp only
    cases makeTarget w n d K t (mu w n t) (endpointAt w n t) q with
    | none => rfl
    | some target =>
      simp only [Option.map_some, updateSaved, ite_eq_right (Ne.symm diff)]

/-- A future visited event of the source weight is covered by a live target
at every intervening pointer. The stored cell need not be the current cell. -/
theorem Problem.target_until (pr : Problem w n p r) (src : Threshold w n x a G A i)
    (cur : Threshold w n i (mu w n i) (endpointAt w n i) C N)
    (near : 3*mu w n i < 7*a) (vi : visited w n p i)
    (found : source w n i (mu w n i) (slotsAt w n p i) = some (a,G))
    (iy : i < y) (yn : y < N) (yr : y < r) (vy : visited w n p y) (ev : Event w n y a J)
    (it : i < t) (ty : t ≤ y) :
    LiveTarget w n a J (N-J) (history w n p t).cut (slotsAt w n p t (bucket a)).saved := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases eq : i = t
    · subst t
      obtain ⟨h, update⟩ := pr.visit_step (by omega : i < r) vi
      have live := makeTarget_live src cur near h.progress (pr.after iy (by omega) vy) yn ev
      rw [update]
      simp only [updated, change, install, found]
      generalize makeTarget w n a G i (mu w n i) (endpointAt w n i)
        (history w n p (i+1)).cut = new at live ⊢
      cases new with
      | none =>
        obtain ⟨_, _, _, _, hf⟩ := live
        contradiction
      | some target =>
        simp only [Option.map_some, updateSaved, ite_true]
        exact live
    have live := ih (by omega) (by omega)
    by_cases vt : visited w n p t
    · have cut : (history w n p t).cut = t := vt
      rw [cut] at live
      obtain ⟨h, update⟩ := pr.visit_step (by omega : t < r) vt
      have ok := pr.visit_records (by omega : t ≤ r) vt
      have ht := pr.past_endpoint (by omega : i < t) (by omega) vi vt
      have qy := pr.after (by omega : t < y) (by omega) vy
      rw [update, saved_move ok.pending h src cur near ht ty yn ev]
      exact live.move (Nat.le_trans h.start (Nat.le_of_lt h.progress)) (Nat.le_trans qy ev.start)
    · unfold slotsAt at *
      rw [skip_history vt]
      exact live

/-- A hit in the real scan leaves a strict sub-quantum tail before the
common threshold. -/
theorem Problem.short_tail (pr : Problem w n p r) (src : Threshold w n x a G A i)
    (cur : Threshold w n i (mu w n i) (endpointAt w n i) C N)
    (near : 3*mu w n i < 7*a) (vi : visited w n p i)
    (found : source w n i (mu w n i) (slotsAt w n p i) = some (a,G))
    (iy : i < y) (yn : y < N) (yr : y < r) (vy : visited w n p y)
    (ev : Event w n y a (endpointAt w n y)) (eq : mu w n y = a) :
    thresholdAt w n y = N ∧
    N < (history w n p (y+1)).cut + quantum a := by
  have hy := pr.past_endpoint iy (by omega) vi vy
  have cy := Nat.lt_of_le_of_lt cur.ch hy
  have same := (near_reuse src cur near).same cy yn ev.threshold
  have live := pr.target_until src cur near vi found iy yn yr vy ev iy (Nat.le_refl _)
  rw [show (history w n p y).cut = y from vy] at live
  have before := ev.threshold.hn
  rw [same] at before
  have next : (history w n p (y+1)).cut = endpointAt w n y +
      jump w n a (endpointAt w n y) y (slotsAt w n p y (bucket a)).saved := by
    rw [step_history vy, ← eq]
    rfl
  rw [next]
  exact ⟨by unfold thresholdAt; rw [eq]; exact same, (live.residual before).2⟩

/-- The concrete weights, with zero at every skipped or unit cut, satisfy
the local premises of the segment argument. -/
theorem Problem.trace (pr : Problem w n p r) :
    Amortized.Trace (weightAt w n p) (thresholdAt w n) r := by
  constructor
  · intro x xr pos
    have th := (pr.active xr pos).threshold
    exact Nat.lt_of_le_of_lt th.start th.hn
  · intro x pos xr _
    exact pr.double xr pos
  · intro x y pos xy yn yr
    by_cases py : 0 < weightAt w n p y
    · have th := (pr.active (by omega : x < r) pos).threshold
      have hy := pr.past_endpoint xy (by omega) (weight_pos.mp pos).1 (weight_pos.mp py).1
      rw [weight_eq pos, weight_eq py]
      exact th.small y (Nat.lt_of_le_of_lt th.ch hy) yn (weight_pos.mp py).2
    · omega
  · intro x y pos xr near iy yn yr
    by_cases py : 0 < weightAt w n p y
    · have pi : 0 < weightAt w n p (thresholdAt w n x) :=
        Nat.lt_of_lt_of_le (by omega) (pr.double xr pos)
      have vi := (weight_pos.mp pi).1
      have vy := (weight_pos.mp py).1
      have src := (pr.active xr pos).threshold
      have cur := (pr.active (by omega : thresholdAt w n x < r) pi).threshold
      have found := pr.select xr pos near
      have hy := pr.past_endpoint iy (by omega) vi vy
      rw [weight_eq pi, weight_eq pos] at near
      rw [weight_eq pos, weight_eq py]
      rcases (near_reuse src cur near).small y (Nat.lt_of_le_of_lt cur.ch hy) yn with eq | small
      · have ev := pr.active yr py
        rw [eq] at ev
        obtain ⟨same, tail⟩ := pr.short_tail src cur near vi found iy yn yr vy ev eq
        refine .inr ⟨eq, same, ?_⟩
        intro z yz _ zr pz
        have after := pr.after yz (by omega) (weight_pos.mp pz).1
        rw [same]
        exact Nat.lt_of_lt_of_le tail (Nat.add_le_add_right after _)
      · exact .inl small
    · left; omega
  · intro x y s xy yr sx xs sy ys
    have px : 0 < weightAt w n p x := by omega
    have py : 0 < weightAt w n p y := by omega
    have hy := pr.past_endpoint xy (by omega) (weight_pos.mp px).1 (weight_pos.mp py).1
    rw [weight_eq px] at sx xs
    rw [weight_eq py] at sy ys
    exact Amortized.dyadic_spacing (pr.active (by omega) px) (pr.active yr py) hy sx xs sy ys

/-- Total non-unit weight of the actual execution up to the answer. -/
theorem Problem.linear (pr : Problem w n p r) : Amortized.total (weightAt w n p) r ≤ 64*p :=
  pr.trace.linear pr.weight_bound

end Leftmost

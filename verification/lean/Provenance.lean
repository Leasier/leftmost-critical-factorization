import PackedScan

/-!
# Historical witnesses for every packed record (Section 7)

The local invariant used by the evaluator gives a safety guarantee for
future hits. Here the cut-indexed history yields the converse direction of
the bookkeeping: every occupied field traces back to actual visited cuts.
No assumption is made that a saved target will be needed, or that its
endpoint is still ahead of the pointer within the current grid cell.
-/

namespace Leftmost

universe u
variable {α : Type u} [DecidableEq α] {w : Nat → α}
variable {n p r t b v a G N i J : Nat} {entry : Pending} {z : Target}

/-- A pending entry was inserted by an actual non-unit event at `v` and
has remained unchanged from the insertion through history index `t`. -/
structure PendingOrigin (w : Nat → α) (n p t b : Nat) (entry : Pending)
    (v a G N : Nat) : Prop where
  earlier : v < t
  seen : visited w n p v
  weight : a = mu w n v
  endpoint : G = endpointAt w n v
  threshold : N = thresholdAt w n v
  event : Threshold w n v a G (lastFull w n v a G) N
  address : b = bucket a
  past : G < (history w n p t).cut
  future : (history w n p t).cut ≤ N
  written : record w n a G = some entry
  kept : ∀ j, v < j → j ≤ t → (slotsAt w n p j b).pending = some entry

private theorem PendingOrigin.next (o : PendingOrigin w n p t b entry v a G N)
    (lo : G < (history w n p (t+1)).cut) (hi : (history w n p (t+1)).cut ≤ N)
    (stored : (slotsAt w n p (t+1) b).pending = some entry) :
    PendingOrigin w n p (t+1) b entry v a G N := by
  have early := o.earlier
  refine ⟨by omega, o.seen, o.weight, o.endpoint, o.threshold, o.event, o.address,
    lo, hi, o.written, ?_⟩
  intro j hj hj'
  by_cases h : j = t+1
  · exact h.symm ▸ stored
  exact o.kept j hj (by omega)

/-- Converse to persistence of a given event. Every occupied pending field
has a genuine visited origin, including at indices skipped by the scan. -/
theorem Problem.pending_origin (pr : Problem w n p r) (tr : t ≤ r)
    (stored : (slotsAt w n p t b).pending = some entry) :
    ∃ v a G N, PendingOrigin w n p t b entry v a G N := by
  induction t with
  | zero =>
    have empty : slotsAt w n p 0 b = {} := by
      change readSlot 0 b = {}
      simp [readSlot]
    rw [empty] at stored
    contradiction
  | succ t ih =>
    by_cases seen : visited w n p t
    · obtain ⟨adv, upd⟩ := pr.visit_step tr seen
      have hit := stored
      rw [upd] at hit
      by_cases high : bucket (mu w n t) < b
      · rw [updated_high high] at hit
        obtain ⟨v, a, G, N, o⟩ := ih (by omega) hit
        have lo := o.past
        have hi := o.future
        rw [show (history w n p t).cut = t from seen] at lo hi
        rw [o.address] at high
        have next := (adv.survives o.event lo hi high).1
        have start := adv.start
        have progress := adv.progress
        exact ⟨v, a, G, N, o.next (by omega) next stored⟩
      have push : b = bucket (mu w n t) ∧ 1 < mu w n t ∧
          record w n (mu w n t) (endpointAt w n t) = some entry := by
        simp only [updated, change, updatePending, pushPending, ite_eq_right high] at hit
        split at hit
        · split at hit
          · exact ⟨by assumption, by assumption, hit⟩
          · contradiction
        · contradiction
      refine ⟨t, mu w n t, endpointAt w n t, thresholdAt w n t, Nat.lt_succ_self _, seen,
        rfl, rfl, rfl, (adv.event push.2.1).threshold, push.1, adv.progress, adv.limited push.2.1,
        push.2.2, ?_⟩
      intro j hj hj'
      rwa [show j = t+1 by omega]
    · have prev := stored
      unfold slotsAt at prev
      rw [skip_history seen] at prev
      obtain ⟨v, a, G, N, o⟩ := ih (by omega) prev
      exact ⟨v, a, G, N, o.next (by rw [skip_history seen]; exact o.past)
        (by rw [skip_history seen]; exact o.future) stored⟩

/-- The rank, residue, absolute cell and decoded pair all refer to the
same historical endpoint, even before the record becomes due. -/
theorem PendingOrigin.exact (o : PendingOrigin w n p t b entry v a G N) :
    let c := (history w n p t).cut
    rankOf w n a G = some entry.rank ∧ entry.residue = (G / scale a) % 4 ∧
    recoverCell (c / bandScale b) entry.residue = G / scale a ∧
    waiting w n c (slotsAt w n p t) b = some (a,G) := by
  have written := o.written
  obtain ⟨rank, eq, he⟩ := Option.map_eq_some_iff.mp written
  have past := o.past
  have future := o.future
  have lo := o.event.ch
  have hi := o.event.nc
  have wide := lt_twice_scale o.event.least.1.1
  have stored := o.kept t o.earlier (Nat.le_refl _)
  subst entry
  refine ⟨eq, rfl, ?_, ?_⟩
  · rw [o.address, bandScale_bucket o.event.least.1.1]
    exact recoverCell_pending (scale_pos a) (Nat.le_of_lt past) (by omega)
  · unfold waiting
    rw [stored, ← written, o.address]
    exact o.event.unpack past future

/-- All and only due records lie in the inspected prefix. Strict scale
separation holds before the threshold except for the possible unit case. -/
theorem PendingOrigin.due (o : PendingOrigin w n p t b entry v a G N) :
    let c := (history w n p t).cut
    (b ≤ bucket (mu w n c) ↔ c = N) ∧
    (c < N → 2 * mu w n c ≤ a ∧ (1 < mu w n c → 2 * mu w n c < a)) := by
  have hn := o.event.stop
  have past := o.past
  have ch := o.event.ch
  rw [o.address]
  exact ⟨o.event.due past o.future (mu_spec w (by omega) _), fun h =>
    ⟨o.event.before past h, o.event.small _ (by omega) h⟩⟩

/-- The actual selected near-doubling source always comes from a pending
record of an earlier visited event, with threshold exactly at this cut. -/
theorem Problem.source_origin (pr : Problem w n p r) (ir : i < r) (seen : visited w n p i)
    (src : source w n i (mu w n i) (slotsAt w n p i) = some (a,G)) :
    (∃ v entry, PendingOrigin w n p i (bucket a) entry v a G i) ∧
    2*a ≤ mu w n i ∧ 3*mu w n i < 7*a := by
  obtain ⟨b, hb, selected⟩ := pick_some src
  obtain ⟨decoded, lo, hi⟩ := nearEntry_iff.mp selected
  refine ⟨?_, lo, hi⟩
  cases hs : (slotsAt w n p i b).pending with
  | none => simp [waiting, hs, unpackPending] at decoded
  | some f =>
    obtain ⟨v, d, H, N, o⟩ := pr.pending_origin (Nat.le_of_lt ir) hs
    have pair := o.exact.2.2.2
    have due := o.due.1
    rw [show (history w n p i).cut = i from seen] at pair due
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (pair.symm.trans decoded))
    have he := due.mp (by omega)
    subst N
    exact ⟨v, f, o.address ▸ o⟩

/-- The optional write performed at `i` when the cut is visited. -/
def targetWrite (w : Nat → α) (n p i : Nat) : Option (Nat × Target) :=
  install w n i (mu w n i) (endpointAt w n i) (history w n p (i+1)).cut
    (source w n i (mu w n i) (slotsAt w n p i))

theorem Problem.saved_step (pr : Problem w n p r) (ir : i < r) (seen : visited w n p i)
    (b : Nat) :
    (slotsAt w n p (i+1) b).saved = updateSaved i (history w n p (i+1)).cut b
      (slotsAt w n p i b).saved (targetWrite w n p i) := by
  rw [(pr.visit_step ir seen).2]
  rfl

/-- Both cuts involved in a target write are actual visits. The selected
entry comes from `v`, is due at `i`, and survives up to that visit. -/
structure Generated (w : Nat → α) (n p b v a G i J : Nat) : Prop where
  prior : ∃ f, PendingOrigin w n p i (bucket a) f v a G i
  seen : visited w n p i
  event : Event w n i (mu w n i) (endpointAt w n i)
  selected : source w n i (mu w n i) (slotsAt w n p i) = some (a,G)
  lower : 2*a ≤ mu w n i
  upper : 3*mu w n i < 7*a
  address : b = bucket a
  coordinate : J = target G (endpointAt w n i) (mu w n i)
  ahead : (history w n p (i+1)).cut ≤ J
  fits : J+a ≤ endpointAt w n i + mu w n i
  written : ∃ birth, targetWrite w n p i = some (b,birth)

/-- The stored rank and jump are the ones assigned at generation. The
distance to the cell evolves with the pointer. The endpoint itself can
already be behind the pointer while its cell is still current. -/
structure TargetOrigin (w : Nat → α) (n p t b : Nat) (z : Target)
    (v a G i J : Nat) : Prop extends Generated w n p b v a G i J where
  earlier : i < t
  rank : rankOf w n a J = some z.rank
  units : z.units = (i-G) / quantum a
  cell : (history w n p t).cut / scale a + z.delta = J / scale a
  latest : ∀ j, i < j → j < t → visited w n p j →
    ∀ data, targetWrite w n p j ≠ some (b,data)
  kept : ∀ j, i < j → j ≤ t →
    (history w n p j).cut / scale a ≤ J / scale a ∧
    (slotsAt w n p j b).saved = some
      ⟨z.rank, J / scale a - (history w n p j).cut / scale a, z.units⟩

private theorem Problem.target_birth (pr : Problem w n p r) (ir : i < r) (seen : visited w n p i)
    (created : targetWrite w n p i = some (b,z)) :
    ∃ v a G J, TargetOrigin w n p (i+1) b z v a G i J := by
  have stored : (slotsAt w n p (i+1) b).saved = some z := by
    rw [pr.saved_step ir seen, created]
    simp [updateSaved]
  have write := created
  unfold targetWrite install at write
  split at write
  · contradiction
  · rename_i a G src
    obtain ⟨⟨v, f, prior⟩, lo, hi⟩ := pr.source_origin ir seen src
    have weight := prior.event.weight
    have ev := (pr.visit_step ir seen).1.event (by omega)
    obtain ⟨birth, made, eq⟩ := Option.map_eq_some_iff.mp write
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    unfold makeTarget at made
    dsimp only at made
    split at made
    · rename_i bounds
      obtain ⟨rank, code, rfl⟩ := Option.map_eq_some_iff.mp made
      have cell := Nat.div_le_div_right (c := scale a) bounds.1
      refine ⟨v, a, G, target G (endpointAt w n i) (mu w n i),
        ⟨⟨f, prior⟩, seen, ev, src, lo, hi, rfl, rfl, bounds.1, bounds.2, ⟨_, created⟩⟩,
        Nat.lt_succ_self _, code, rfl, ?_, ?_, ?_⟩
      · dsimp only
        omega
      · intro j hj hj'
        omega
      · intro j hj hj'
        rw [show j = i+1 by omega]
        exact ⟨cell, stored⟩
    · contradiction

private theorem TargetOrigin.next {z' : Target} (o : TargetOrigin w n p t b z v a G i J)
    (mono : (history w n p t).cut ≤ (history w n p (t+1)).cut)
    (unchanged : visited w n p t → ∀ data, targetWrite w n p t ≠ some (b,data))
    (moved : moveTarget b (history w n p t).cut (history w n p (t+1)).cut (some z) = some z')
    (stored : (slotsAt w n p (t+1) b).saved = some z') :
    TargetOrigin w n p (t+1) b z' v a G i J := by
  obtain ⟨_, prior⟩ := o.prior
  have scaleEq : bandScale b = scale a := by
    rw [o.address, bandScale_bucket prior.event.least.1.1]
  have start := o.earlier
  have cell := o.cell
  have progress := Nat.div_le_div_right (c := scale a) mono
  simp only [moveTarget, scaleEq] at moved
  split at moved
  · rename_i valid
    obtain rfl := Option.some.inj moved
    refine ⟨o.toGenerated, by omega, o.rank, o.units, ?_, ?_, ?_⟩
    · dsimp only
      omega
    · intro j ij jt
      by_cases h : j = t
      · exact h.symm ▸ unchanged
      exact o.latest j ij (by omega)
    · intro j ij jt
      by_cases h : j = t+1
      · subst j
        refine ⟨by omega, ?_⟩
        rw [stored]
        simp only [Option.some.injEq, Target.mk.injEq, true_and, and_true]
        omega
      exact o.kept j ij (by omega)
  · contradiction

/-- Every saved field was generated by a real input event. It has never
been overwritten since its creation and all its cell updates succeeded. -/
theorem Problem.target_origin (pr : Problem w n p r) (tr : t ≤ r)
    (stored : (slotsAt w n p t b).saved = some z) :
    ∃ v a G i J, TargetOrigin w n p t b z v a G i J := by
  induction t generalizing z with
  | zero =>
    have empty : slotsAt w n p 0 b = {} := by
      change readSlot 0 b = {}
      simp [readSlot]
    rw [empty] at stored
    contradiction
  | succ t ih =>
    by_cases fresh : visited w n p t ∧ ∃ data, targetWrite w n p t = some (b,data)
    · obtain ⟨seen, data, created⟩ := fresh
      rw [pr.saved_step tr seen, created] at stored
      simp only [updateSaved, ↓reduceIte, Option.some.injEq] at stored
      subst data
      obtain ⟨v, a, G, J, result⟩ := pr.target_birth tr seen created
      exact ⟨v, a, G, t, J, result⟩
    have unchanged (seen : visited w n p t) (data : Target) :
        targetWrite w n p t ≠ some (b,data) := fun eq => fresh ⟨seen, data, eq⟩
    have moved : moveTarget b (history w n p t).cut (history w n p (t+1)).cut
        (slotsAt w n p t b).saved = some z := by
      rw [← stored]
      by_cases seen : visited w n p t
      · rw [pr.saved_step tr seen, show (history w n p t).cut = t from seen]
        cases he : targetWrite w n p t with
        | none => rfl
        | some pair =>
          obtain ⟨c, data⟩ := pair
          have diff : b ≠ c := fun e => unchanged seen data (by rw [e, he])
          simp [updateSaved, diff]
      · unfold slotsAt
        rw [skip_history seen]
        cases (readSlot (history w n p t).table b).saved <;> simp [moveTarget]
    cases old : (slotsAt w n p t b).saved with
    | none => rw [old] at moved; contradiction
    | some prev =>
      obtain ⟨v, a, G, i, J, o⟩ := ih (by omega) old
      rw [old] at moved
      exact ⟨v, a, G, i, J, o.next (pr.history_mono (Nat.le_succ t) tr) unchanged moved stored⟩

/-- The two terminal blocks agree letter by letter. In particular this
holds for false positive candidates that are never subsequently visited. -/
theorem Generated.block (gen : Generated w n p b v a G i J) :
    ∀ x, x < a → w (G+x) = w (J+x) := by
  obtain ⟨_, prior⟩ := gen.prior
  have fit := gen.fits
  rw [gen.coordinate] at fit ⊢
  exact target_sound prior.event gen.event.threshold fit

/-- Block equality transfers primitivity and the intrinsic distance without
assuming there is an actual square at the target. -/
theorem Generated.intrinsic_eq (gen : Generated w n p b v a G i J) :
    Primitive (slice w J) a ∧ intrinsic (slice w J) a = i-G := by
  obtain ⟨_, prior⟩ := gen.prior
  have same : cycle (slice w J) a = cycle (slice w G) a := by
    funext j
    exact (gen.block _ (Nat.mod_lt j prior.event.least.1.1)).symm
  constructor
  · rw [primitive_iff, same]
    exact primitive_iff.mp prior.event.primitive
  · have eq := prior.event.intrinsic_eq
    unfold intrinsic at eq ⊢
    rw [same]
    omega

/-- Exact absolute cell, then exact pair. This uses the pointer's current
cell even if the original relative displacement has since changed. -/
theorem TargetOrigin.exact (o : TargetOrigin w n p t b z v a G i J) :
    let c := (history w n p t).cut
    c / bandScale b + z.delta = J / scale a ∧
    decode w n b (c / bandScale b + z.delta) z.rank = some (a,J) := by
  obtain ⟨_, prior⟩ := o.prior
  have cell := o.cell
  dsimp only
  rw [o.address, bandScale_bucket prior.event.least.1.1, cell]
  exact ⟨rfl, (rankOf_spec o.rank).2⟩

/-- Both the encoded jump and the effective jump (at least one) are safe,
and the effective jump leaves a residual strictly shorter than one quantum. -/
theorem TargetOrigin.rounding (o : TargetOrigin w n p t b z v a G i J) :
    let f := intrinsic (slice w J) a
    z.units = f / quantum a ∧ z.units * quantum a ≤ f ∧
    max 1 (z.units * quantum a) ≤ f ∧ f < max 1 (z.units * quantum a) + quantum a := by
  obtain ⟨_, prior⟩ := o.prior
  have before := prior.event.hn
  dsimp only
  rw [o.toGenerated.intrinsic_eq.2, o.units]
  exact ⟨rfl, Nat.div_mul_le_self _ _, rounded_spec (by omega)⟩

/-- Every actual hit on this field reconstructs the same historical key,
even when the candidate list contains duplicates or spurious pairs. -/
theorem TargetOrigin.unique_hit (o : TargetOrigin w n p t b z v a G i J)
    {d H : Nat} (hd : 0 < d) (hb : bucket d = b)
    (cell : (history w n p t).cut / scale d + z.delta = H / scale d)
    (decoded : decode w n (bucket d) (H / scale d) z.rank = some (d,H)) :
    d = a ∧ H = J := by
  have hit := o.exact.2
  rw [← hb, bandScale_bucket hd, cell] at hit
  exact Prod.mk.inj (Option.some.inj (decoded.symm.trans hit))

/-- A jump past `H + 1` leaves less than one quantum of the event
that **took** the jump. A smaller event skipped by that jump need
not give a valid scale for this residual. The strict local-period
bound likewise applies to the extra cuts after `H`. -/
theorem Problem.jump_residual (pr : Problem w n p r) (ir : i < r)
    (seen : visited w n p i)
    (extra : endpointAt w n i + 1 < (history w n p (i+1)).cut) :
    let q := (history w n p (i+1)).cut
    q ≤ thresholdAt w n i ∧ thresholdAt w n i < q + quantum (mu w n i) ∧
    ∀ j, endpointAt w n i < j → j < q → mu w n j < mu w n i := by
  have adv := (pr.visit_step ir seen).1
  have next : (history w n p (i+1)).cut = endpointAt w n i +
      jump w n (mu w n i) (endpointAt w n i) i
        (slotsAt w n p i (bucket (mu w n i))).saved := by
    rw [step_history seen]
    rfl
  rw [next] at extra
  cases stored : (slotsAt w n p i (bucket (mu w n i))).saved with
  | none => simp [stored, jump] at extra
  | some z =>
    rw [stored, jump] at extra next
    split at extra
    case isFalse => omega
    rename_i tests
    rw [ite_eq_left tests] at next
    split at extra
    case isFalse => omega
    rename_i decoded
    rw [ite_eq_left decoded] at next
    obtain ⟨v, a, G, t, J, origin⟩ := pr.target_origin (Nat.le_of_lt ir) stored
    have cell : (history w n p i).cut / scale (mu w n i) + z.delta =
        endpointAt w n i / scale (mu w n i) := by
      rw [show (history w n p i).cut = i from seen]
      exact tests.2
    obtain ⟨rfl, rfl⟩ := origin.unique_hit (by omega : 0 < mu w n i) rfl cell decoded
    have th := (adv.event tests.1).threshold
    have safe := adv.limited tests.1
    refine ⟨safe, ?_, fun j hj jq =>
      th.below j (Nat.lt_of_le_of_lt th.ch hj) (Nat.lt_of_lt_of_le jq safe)⟩
    have bound := origin.rounding.2.2.2
    dsimp only [thresholdAt]
    rw [th.intrinsic_eq, next]
    omega

/-- Section 7 at any history prefix. In particular it holds at every
iteration, including the final one. All earlier cuts are noncritical,
and every occupied field has one of the historical witnesses above. -/
theorem Problem.provenance (pr : Problem w n p r) (tr : t ≤ r) :
    let state := history w n p t
    Invariant w n p r state ∧
    (∀ j, j < state.cut → ¬ Critical w n p j) ∧
    (∀ b f, (readSlot state.table b).pending = some f →
      ∃ v a G N, PendingOrigin w n p t b f v a G N) ∧
    (∀ b z, (readSlot state.table b).saved = some z →
      ∃ v a G i J, TargetOrigin w n p t b z v a G i J) := by
  have inv := (pr.invariant tr).1
  refine ⟨inv, ?_, fun _ _ => pr.pending_origin tr, fun _ _ => pr.target_origin tr⟩
  intro j hj crit
  exact Nat.not_le_of_gt hj (Nat.le_trans inv.bound (pr.first.2 j crit))

end Leftmost

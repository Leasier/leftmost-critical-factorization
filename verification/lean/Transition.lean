import Step

/-!
# Local invariants of Algorithm 1

The arguments apply simultaneously to every pending record. In particular,
a jump computed with one target cannot overtake the threshold of an unrelated
event. The size and schedule of the physical table refresh are checked too.
-/

namespace Leftmost
universe u
variable {α : Type u} [DecidableEq α] {w : Nat → α}
variable {n p r v a G A N i D H C b q j table : Nat} {s : Slots}

structure Problem (w : Nat → α) (n p r : Nat) : Prop where
  period : Least (Period w n) p
  first : Least (Critical w n p) r

omit [DecidableEq α] in
theorem Problem.positive (pr : Problem w n p r) : 0 < n :=
  Nat.lt_of_lt_of_le pr.period.1.1 pr.period.1.2.1

theorem Problem.answer (pr : Problem w n p r) : mu w n r = p :=
  (mu_spec w pr.positive r).unique pr.first.1.2

theorem Problem.range (pr : Problem w n p r) :
    (initial w n p).cut ≤ r ∧ r < p ∧ p ≤ n := by
  have hp := pr.period.1.1
  have hn := pr.period.1.2.1
  simp only [initial]
  split
  · next eq =>
    subst p
    have := pr.first.unique (period_one pr.period)
    omega
  · have hk := repeatLength_spec pr.period (by omega)
    have := leftmost_characterization pr.period hk pr.first
    omega

theorem Problem.before (pr : Problem w n p r) (start : (initial w n p).cut ≤ i)
    (ir : i < r) (hd : Least (Local w n i) D) :
    D < p ∧ D < i ∧ i+D < n := by
  obtain ⟨_, rp, _⟩ := pr.range
  have hk := repeatLength_spec pr.period (by omega)
  simp only [initial, ite_eq_right (by omega : p ≠ 1)] at start
  have inside := internal_before pr.period hk pr.first start ir hd
  omega

/-- A stable record invariant at the current scan pointer. -/
structure Records (w : Nat → α) (n i : Nat) (s : Slots) : Prop where
  pending : PendingOK w n i s
  sound : ∀ b, SoundTarget w n b i (s b).saved

theorem Records.valid (ok : Records w n i s) (b : Nat) : (s b).Valid :=
  ⟨ok.pending.bits b, (ok.sound b).valid⟩

/-- Consequences of a nonterminal step, including the complete set of cuts
that it discharges. -/
structure Advance (w : Nat → α) (n i D H q : Nat) : Prop where
  least : Least (Local w n i) D
  start : i ≤ H
  stop : H + D < n
  progress : H < q
  skip : ∀ y, i ≤ y → y < q → mu w n y ≤ D
  event : 1 < D → Event w n i D H
  limited : 1 < D → q ≤ reach w n D H

theorem Problem.advance (pr : Problem w n p r) (start : (initial w n p).cut ≤ i)
    (ir : i < r) (ok : Records w n i s) (hd : Least (Local w n i) D)
    (eh : H = extend w n i D) (eq : q = advance w n i D H s) :
    Advance w n i D H q := by
  subst H q
  obtain ⟨dp, di, _⟩ := pr.before start ir hd
  have big : D < mu w n r := by rwa [pr.answer]
  have hr := pr.first.1.1
  obtain ⟨ih, _, stop, run, _⟩ := extension hd.1 ir hr big
  have event (h : 1 < D) := event_of_large h hd (by omega) ir hr big
  have limited (h : 1 < D) := ((ok.sound (bucket D)).safe (event h)).2.2
  refine ⟨hd, ih, stop, Nat.lt_add_of_pos_right (jump_pos _ _ _ _ _ _), ?_, event, limited⟩
  intro y iy yq
  rcases Nat.lt_or_ge (extend w n i D) y with hy | hy
  · by_cases h : 1 < D
    · have th := (event h).threshold
      have yf := Nat.lt_of_lt_of_le yq (limited h)
      exact Nat.le_of_lt (th.below y (Nat.lt_of_le_of_lt th.ch hy) yf)
    have := hd.1.1
    have : D = 1 := by omega
    subst D
    simp only [Leftmost.advance, jump_one] at yq
    omega
  · exact (mu_spec w pr.positive y).2 _ (run.localAt hd.1.1 (Nat.sub_le_sub_right iy D) hy)

/-- No cut whose weight exceeds `D` can be passed. -/
theorem Advance.not_past (h : Advance w n i D H q) (ij : i ≤ j) (big : D < mu w n j) :
    q ≤ j := Nat.le_of_not_gt fun lt => Nat.not_le_of_gt big (h.skip j ij lt)

/-- The due buckets form precisely the low prefix inspected by the scan.
Every other record is still pending when we arrive at `q`. -/
theorem Advance.survives (h : Advance w n i D H q)
    (th : Threshold w n v a G A N) (gi : G < i) (low : i ≤ N) (high : bucket D < bucket a) :
    q ≤ N ∧ 2*D ≤ a := by
  have early : i < N := Nat.lt_of_le_of_ne low fun e =>
    Nat.not_le_of_gt high ((th.due gi low h.least).mpr e)
  have small := th.before gi early
  have hn := th.stop
  rw [(mu_spec w (by omega) i).unique h.least] at small
  have dbl := th.double
  have pos := h.least.1.1
  exact ⟨h.not_past low (by omega), small⟩

/-- Full logical update, before restricting to the physically refreshed prefix. -/
def updated (w : Nat → α) (n i D H q : Nat) (s : Slots) : Slots :=
  change i D q s (pushPending w n D H) (install w n i D H q (source w n i D s))

theorem updated_high (high : bucket D < b) :
    (updated w n i D H q s b).pending = (s b).pending := by
  simp [updated, change, updatePending, high]

theorem updated_push (big : 1 < D) :
    (updated w n i D H q s (bucket D)).pending = record w n D H := by
  simp [updated, change, updatePending, pushPending, big]

theorem PendingOK.update (ok : PendingOK w n i s) (h : Advance w n i D H q) :
    PendingOK w n q (updated w n i D H q s) := by
  let s' := updated w n i D H q s
  have ip := h.start
  have hq := h.progress
  have witness : ∀ b f, (s' b).pending = some f →
      ∃ v a G A N, Threshold w n v a G A N ∧ b = bucket a ∧ G < q ∧ q ≤ N ∧
      (s' b).pending = record w n a G := by
    intro b f he
    rcases Nat.lt_or_ge (bucket D) b with high | low
    · have kept : (s' b).pending = (s b).pending := updated_high high
      obtain ⟨x, d, J, B, M, th, rfl, ji, im, rep⟩ := ok.valid b f (kept.symm.trans he)
      exact ⟨x, d, J, B, M, th, rfl, by omega, (h.survives th ji im high).1, kept.trans rep⟩
    · have eq : b = bucket D ∧ 1 < D := by
        simp only [s', updated, change, updatePending, pushPending,
          ite_eq_right (Nat.not_lt_of_ge low)] at he
        split at he
        · split at he <;> first | contradiction | exact ⟨by assumption, by assumption⟩
        · contradiction
      obtain ⟨rfl, big⟩ := eq
      exact ⟨i, D, H, _, _, (h.event big).threshold, rfl, hq, h.limited big, updated_push big⟩
  have prior : ∀ b a G, waiting w n q s' b = some (a,G) →
      (b = bucket D ∧ a = D) ∨
        (bucket D < b ∧ 2*D ≤ a ∧ waiting w n i s b = some (a,G)) := by
    intro b a G hit
    by_cases high : bucket D < b
    · right
      unfold waiting at hit
      rw [updated_high high] at hit
      cases he : (s b).pending with
      | none => simp [he, unpackPending] at hit
      | some f =>
        obtain ⟨x, d, J, B, M, th, rfl, ji, im, rep⟩ := ok.valid b f he
        obtain ⟨qm, sep⟩ := h.survives th ji im high
        rw [rep, th.unpack (by omega) qm] at hit
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hit)
        exact ⟨high, sep, by unfold waiting; rw [rep, th.unpack ji im]⟩
    · left
      by_cases eq : b = bucket D ∧ 1 < D
      · obtain ⟨rfl, big⟩ := eq
        unfold waiting at hit
        rw [updated_push big, (h.event big).threshold.unpack hq (h.limited big)] at hit
        exact ⟨rfl, (Prod.mk.inj (Option.some.inj hit)).1.symm⟩
      · have empty : (s' b).pending = none := by
          simp only [s', updated, change, updatePending, pushPending, ite_eq_right high]
          split
          · rw [ite_eq_right (by omega)]
          · rfl
        simp [waiting, empty, unpackPending] at hit
  refine ⟨witness, ?_⟩
  intro b c a G d J bc left right
  rcases prior _ _ _ left with l | l <;> rcases prior _ _ _ right with r | r
  · omega
  · omega
  · omega
  · exact ok.sep bc l.2.2 r.2.2

theorem Records.update (ok : Records w n i s) (h : Advance w n i D H q) :
    Records w n q (updated w n i D H q s) := by
  refine ⟨ok.pending.update h, ?_⟩
  intro b
  have iq := Nat.le_trans h.start (Nat.le_of_lt h.progress)
  have stable := (ok.sound b).move iq
  simp only [updated, change, install]
  cases hs : source w n i D s with
  | none => exact stable
  | some pair =>
    obtain ⟨a,G⟩ := pair
    obtain ⟨x, B, src, lo, hi⟩ := ok.pending.source_sound h.least hs
    have big := src.weight
    have cur := (h.event (by omega)).threshold
    have good := makeTarget_sound src cur hi h.progress
    dsimp only
    cases ht : makeTarget w n a G i D H q with
    | none => exact stable
    | some t =>
      simp only [Option.map_some, updateSaved]
      split
      · next hb => rw [hb, ← ht]; exact good
      · exact stable

/-- No update is necessary past the last changed scale and the pending prefix. -/
theorem updated_outside (ok : Records w n i s) (h : Advance w n i D H q)
    (above : updateSize p i D q ≤ b) (high : b < capacity p ∨ s b = {}) :
    updated w n i D H q s b = s b := by
  have lo : bucket D < b := by unfold updateSize at above; omega
  have saved : moveTarget b i q (s b).saved = (s b).saved := by
    rcases high with within | empty
    · have grid := Amortized.unchanged_band (b := b) (x := i) (y := q)
        (by unfold updateSize at above; omega) within
      cases he : (s b).saved <;> simp [moveTarget, grid]
    · rw [empty]; rfl
  have fresh : ∀ t, install w n i D H q (source w n i D s) ≠ some (b,t) := by
    intro t ht
    unfold install at ht
    cases hs : source w n i D s with
    | none => rw [hs] at ht; contradiction
    | some pair =>
      obtain ⟨a,G⟩ := pair
      obtain ⟨_, _, src, sep, _⟩ := ok.pending.source_sound h.least hs
      have := bucket_lt_of_double src.least.1.1 sep
      rw [hs] at ht
      obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp ht
      have := (Prod.mk.inj he).1
      omega
  have keep : updateSaved i q b (s b).saved (install w n i D H q (source w n i D s)) =
      (s b).saved := by
    cases hf : install w n i D H q (source w n i D s) with
    | none => exact saved
    | some pair =>
      obtain ⟨c,t⟩ := pair
      have hbc : b ≠ c := by
        intro eq
        subst c
        exact fresh t hf
      simp [updateSaved, hbc, saved]
  simp only [updated, change, updatePending, ite_eq_left lo, keep]

theorem read_outside (fit : table < 2^(30 * capacity p)) (hb : capacity p ≤ b) :
    readSlot table b = {} := by
  apply Eq.trans _ Slot.decode_zero
  unfold readSlot
  have h : table < 2^(30*b) := Nat.lt_of_lt_of_le fit
    (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]
  rfl

variable {st : State}

/-- Bounds on the persistent state. The total number of live bits includes
every reserved bucket and both fields in every bucket. -/
structure Invariant (w : Nat → α) (n p r : Nat) (st : State) : Prop where
  start : (initial w n p).cut ≤ st.cut
  bound : st.cut ≤ r
  space : st.table < 2^(30 * capacity p)
  records : Records w n st.cut (readSlot st.table)

theorem initial_valid (pr : Problem w n p r) : Invariant w n p r (initial w n p) := by
  refine ⟨Nat.le_refl _, pr.range.1, Nat.two_pow_pos _, ?_⟩
  have empty (b : Nat) : readSlot (initial w n p).table b = {} := by
    change readSlot 0 b = {}
    unfold readSlot
    simp
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro b f hf
    simp [empty] at hf
  · intro b c a G d J _ hit _
    simp [waiting, empty, unpackPending] at hit
  · intro b
    rw [empty]
    exact sound_none

/-- The optimized prefix refresh agrees at *all* buckets with the logical
transition. It also preserves the bit bound without re-encoding high slots. -/
theorem step_refines (inv : Invariant w n p r st) (dp : D ≤ p)
    (h : Advance w n st.cut D H q) (eh : H = extend w n st.cut D)
    (eq : q = advance w n st.cut D H (readSlot st.table)) :
    let next := step w n p st.cut st.table D
    next.cut = q ∧
    next.table < 2^(30 * capacity p) ∧
    readSlot next.table = updated w n st.cut D H q (readSlot st.table) := by
  let s := readSlot st.table
  let f := updated w n st.cut D H q s
  let m := updateSize p st.cut D q
  have he : step w n p st.cut st.table D = ⟨q, refresh st.table f m⟩ := by
    subst q H
    rfl
  have fit : m ≤ capacity p := by
    have := bucket_lt_capacity h.least.1.1 dp
    have := Amortized.changes_le_scales st.cut q (p.log2+1)
    unfold m updateSize capacity at *
    omega
  have valid : ∀ b, b < m → (f b).Valid := fun b _ => (inv.records.update h).valid b
  rw [he]
  refine ⟨rfl, refresh_lt valid fit inv.space, ?_⟩
  funext b
  change readSlot (refresh st.table f m) b = f b
  rw [readSlot_refresh valid]
  split
  · rfl
  · next hbm =>
    have hi : b < capacity p ∨ readSlot st.table b = {} := by
      rcases Nat.lt_or_ge b (capacity p) with h | h
      · exact .inl h
      · exact .inr (read_outside inv.space h)
    exact (updated_outside inv.records h (p := p) (Nat.le_of_not_gt hbm) hi).symm

/-- One nonterminal iteration preserves the global invariant, with exact
logical values for the next pointer and for every decoded slot. -/
theorem step_correct (pr : Problem w n p r) (inv : Invariant w n p r st)
    (ir : st.cut < r) (hd : Least (Local w n st.cut) D) :
    let H := extend w n st.cut D
    let next := step w n p st.cut st.table D
    Advance w n st.cut D H next.cut ∧ Invariant w n p r next ∧
    readSlot next.table = updated w n st.cut D H next.cut (readSlot st.table) := by
  have h := pr.advance inv.start ir inv.records hd rfl rfl
  have dp := (pr.before inv.start ir hd).1
  obtain ⟨_, space, slots⟩ := step_refines inv (Nat.le_of_lt dp) h rfl rfl
  have upper := h.not_past (Nat.le_of_lt ir) (by rwa [pr.answer])
  have lower := Nat.le_trans inv.start (Nat.le_trans h.start (Nat.le_of_lt h.progress))
  refine ⟨h, ⟨lower, upper, space, ?_⟩, slots⟩
  rw [slots]
  exact inv.records.update h

end Leftmost

import Certificates
import Threshold

/-!
# Exact pending records and decoding

A slot contains only a rank and two residue bits. Its mathematical meaning
mentions the historical event, but that event is never stored in the scan.
-/

namespace Leftmost

universe u
variable {α : Type u} [DecidableEq α] {w : Nat → α}
variable {n v a G A N i D H C b q j r : Nat} {p : Pending}

def record (w : Nat → α) (n a G : Nat) : Option Pending :=
  (rankOf w n a G).map fun rank => ⟨rank, (G / scale a) % 4⟩

def unpackPending (w : Nat → α) (n i b : Nat) (o : Option Pending) :
    Option (Nat × Nat) :=
  o.bind fun p =>
    decode w n b (recoverCell (i / bandScale b) p.residue) p.rank

theorem record_valid (h : record w n a G = some p) : p.Valid := by
  obtain ⟨_, he, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨(rankOf_spec he).1, Nat.mod_lt _ (by decide)⟩

theorem Threshold.unpack (th : Threshold w n v a G A N) (gi : G < i) (low : i ≤ N) :
    unpackPending w n i (bucket a) (record w n a G) = some (a,G) := by
  have h := th.least.1.1
  have h₁ := th.ch
  have h₂ := th.nc
  have h₃ := lt_twice_scale h
  obtain ⟨r, he⟩ := th.toEvent.ranked
  simp only [unpackPending, record, he, Option.map_some, Option.bind_some, bandScale_bucket h]
  rw [recoverCell_pending (scale_pos a) (Nat.le_of_lt gi) (by omega)]
  exact (rankOf_spec he).2

/-- A cut strictly before a still-pending threshold is at least a factor
of two below its weight. The unit case allows equality at `a = 2`. -/
theorem Threshold.before (th : Threshold w n v a G A N) (gi : G < i) (low : i < N) :
    2 * mu w n i ≤ a := by
  have ch := th.ch
  have h := th.weight
  by_cases huge : 1 < mu w n i
  · have := th.small i (by omega) low huge
    omega
  omega

theorem Threshold.due (th : Threshold w n v a G A N) (gi : G < i) (low : i ≤ N)
    (hd : Least (Local w n i) D) : bucket a ≤ bucket D ↔ i = N := by
  have ha := th.weight
  have hn := th.stop
  have eq := (mu_spec w (by omega) i).unique hd
  constructor
  · intro h
    apply Nat.le_antisymm low
    apply Nat.le_of_not_gt
    intro lt
    have sep := th.before gi lt
    have := bucket_lt_of_double hd.1.1 (by omega : 2*D ≤ a)
    omega
  · intro h
    subst i
    have hb := th.double
    exact bucket_mono th.least.1.1 (by omega)

abbrev Slots := Nat → Slot

def waiting (w : Nat → α) (n i : Nat) (s : Slots) (b : Nat) :=
  unpackPending w n i b (s b).pending

/-- Every occupied slot has a genuine witness. Distinct simultaneously
pending weights are ordered and separated by a factor of at least two. -/
structure PendingOK (w : Nat → α) (n i : Nat) (s : Slots) : Prop where
  valid : ∀ b p, (s b).pending = some p →
    ∃ v a G A N, Threshold w n v a G A N ∧ b = bucket a ∧ G < i ∧ i ≤ N ∧
      (s b).pending = record w n a G
  sep : ∀ ⦃b c a G d H⦄, b < c → waiting w n i s b = some (a,G) →
    waiting w n i s c = some (d,H) → 2*a ≤ d

variable {s : Slots}

theorem PendingOK.bits (ok : PendingOK w n i s) (b : Nat) (p : Pending)
    (h : (s b).pending = some p) : p.Valid := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h'⟩ := ok.valid b p h
  exact record_valid (h'.symm.trans h)

theorem PendingOK.witness (ok : PendingOK w n i s) (h : waiting w n i s b = some (a,G)) :
    ∃ v A N, Threshold w n v a G A N ∧ b = bucket a ∧ G < i ∧ i ≤ N ∧
      (s b).pending = record w n a G := by
  cases hh : (s b).pending with
  | none => simp [waiting, unpackPending, hh] at h
  | some p =>
    obtain ⟨v, d, H, A, N, th, rfl, gi, low, recEq⟩ := ok.valid b p hh
    unfold waiting at h
    rw [recEq, th.unpack gi low] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨v, A, N, th, rfl, gi, low, hh.symm.trans recEq⟩

/-- Retain the near-doubling pair, if any, from the buckets through `B(D)`.
Every due field will be cleared by the transition, including after a hit. -/
def nearEntry (w : Nat → α) (n i D : Nat) (s : Slots) (b : Nat) : Option (Nat × Nat) :=
  match waiting w n i s b with
  | none => none
  | some (a,G) => if 2*a ≤ D ∧ 3*D < 7*a then some (a,G) else none

def pick (f : Nat → Option (Nat × Nat)) : Nat → Option (Nat × Nat)
  | 0 => none
  | b+1 => match f b with
    | some v => some v
    | none => pick f b

def source (w : Nat → α) (n i D : Nat) (s : Slots) :=
  pick (nearEntry w n i D s) (bucket D + 1)

theorem pick_some {f : Nat → Option (Nat × Nat)} {v : Nat × Nat}
    (h : pick f j = some v) : ∃ b, b < j ∧ f b = some v := by
  induction j with
  | zero => contradiction
  | succ j ih =>
    rw [pick] at h
    split at h
    · rename_i h'
      exact ⟨j, by omega, h'.trans h⟩
    · obtain ⟨b, hb, he⟩ := ih h
      exact ⟨b, by omega, he⟩

theorem pick_none {f : Nat → Option (Nat × Nat)} (h : pick f j = none)
    (hb : b < j) : f b = none := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [pick] at h
    split at h
    · contradiction
    · rename_i h'
      by_cases he : b = j
      · exact he.symm ▸ h'
      exact ih h (by omega)

theorem nearEntry_iff : nearEntry w n i D s b = some (a,G) ↔
    waiting w n i s b = some (a,G) ∧ 2*a ≤ D ∧ 3*D < 7*a := by
  unfold nearEntry
  cases waiting w n i s b with
  | none => simp
  | some pair =>
    obtain ⟨d,H⟩ := pair
    simp only [Option.some.injEq, Prod.mk.injEq]
    split <;> simp_all <;> omega

theorem PendingOK.source_sound (ok : PendingOK w n i s) (hd : Least (Local w n i) D)
    (h : source w n i D s = some (a,G)) :
    ∃ v A, Threshold w n v a G A i ∧ 2*a ≤ D ∧ 3*D < 7*a := by
  obtain ⟨b, hb, hit⟩ := pick_some h
  obtain ⟨dec, lo, hi⟩ := nearEntry_iff.mp hit
  obtain ⟨v, A, N, th, rfl, gi, low, _⟩ := ok.witness dec
  have := (th.due gi low hd).mp (by omega)
  subst N
  exact ⟨v, A, th, lo, hi⟩

theorem PendingOK.select (ok : PendingOK w n i s)
    (th : Threshold w n v a G A i) (hd : Least (Local w n i) D)
    (h : (s (bucket a)).pending = record w n a G) (upper : 3*D < 7*a) :
    source w n i D s = some (a,G) := by
  have hn := th.stop
  have dbl := th.double
  rw [(mu_spec w (by omega) i).unique hd] at dbl
  have dec : waiting w n i s (bucket a) = some (a,G) := by
    unfold waiting
    rw [h, th.unpack th.hn (Nat.le_refl _)]
  have hb := bucket_lt_of_double th.least.1.1 dbl
  cases hs : source w n i D s with
  | none =>
    have fail := pick_none (b := bucket a) hs (by omega)
    rw [nearEntry_iff.mpr ⟨dec, dbl, upper⟩] at fail
    contradiction
  | some pair =>
    obtain ⟨d,H⟩ := pair
    obtain ⟨b, _, hit⟩ := pick_some hs
    obtain ⟨dec', lo, hi⟩ := nearEntry_iff.mp hit
    rcases Nat.lt_trichotomy b (bucket a) with hlt | he | hgt
    · have := ok.sep hlt dec' dec
      omega
    · subst b
      exact dec'.symm.trans dec
    · have := ok.sep hgt dec dec'
      omega

end Leftmost

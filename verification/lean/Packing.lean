/-!
# Packed certificates

A pending record uses seven rank bits and two grid bits. The target field
uses seven rank bits, three displacement bits and eleven jump bits.
Ranks in the mathematical candidate list are zero-based. Both fields
reserve the all-zero code for an absent record.
-/

namespace Leftmost

def scale (d : Nat) := 2 ^ d.log2
def width (d : Nat) := max 1 (scale d / 8)
def bucket (d : Nat) := 8 * d.log2 + (d - scale d) / width d
def bandScale (b : Nat) := 2 ^ (b / 8)
def bandWidth (b : Nat) := max 1 (bandScale b / 8)
def bandLo (b : Nat) := bandScale b + b % 8 * bandWidth b
def bandHi (b : Nat) := min (2 * bandScale b) (bandLo b + bandWidth b)
def quantum (a : Nat) := max 1 (a / 1024)

/-- Subtract the unique backwards displacement of at most two cells
consistent with the recorded residue. -/
def recoverCell (curr residue : Nat) : Nat :=
  curr - ((curr % 4 + 4 - residue) % 4)

structure Pending where
  rank : Nat
  residue : Nat
  deriving DecidableEq, Repr

structure Target where
  rank : Nat
  delta : Nat
  units : Nat
  deriving DecidableEq, Repr

structure Slot where
  pending : Option Pending := none
  saved : Option Target := none
  deriving DecidableEq, Repr

def Pending.Valid (p : Pending) : Prop := p.rank < 112 ∧ p.residue < 4

def Target.Valid (t : Target) : Prop := t.rank < 112 ∧ t.delta ≤ 6 ∧ t.units < 2048

def Slot.Valid (s : Slot) : Prop :=
  (∀ p, s.pending = some p → p.Valid) ∧ (∀ t, s.saved = some t → t.Valid)

theorem recoverCell_spec {curr cell : Nat} (lo : cell ≤ curr) (hi : curr ≤ cell+2) :
    recoverCell curr (cell%4) = cell := by
  unfold recoverCell
  omega

theorem recoverCell_pending {H i L : Nat} (hL : 0 < L) (h : H ≤ i) (bound : i < H+2*L) :
    recoverCell (i/L) ((H/L)%4) = H/L := by
  apply recoverCell_spec (Nat.div_le_div_right h)
  have h' := Nat.div_le_div_right (c := L) (Nat.le_of_lt bound)
  rwa [Nat.add_mul_div_right H 2 hL] at h'

theorem quantum_pos (a : Nat) : 0 < quantum a := by
  unfold quantum
  omega

theorem units_lt {a f : Nat} (hf : f < a) : f / quantum a < 2048 := by
  apply (Nat.div_lt_iff_lt_mul (quantum_pos a)).mpr
  unfold quantum
  omega

theorem rounded_spec {a f : Nat} (hf : 0 < f) :
    max 1 (f / quantum a * quantum a) ≤ f ∧
    f < max 1 (f / quantum a * quantum a) + quantum a := by
  have e := Nat.mod_add_div f (quantum a)
  rw [Nat.mul_comm] at e
  have := Nat.mod_lt f (quantum_pos a)
  omega

/-! ## Buckets and scales -/

variable {a d : Nat}

theorem scale_pos (d : Nat) : 0 < scale d :=
  Nat.two_pow_pos _

theorem width_pos (d : Nat) : 0 < width d := by
  unfold width
  omega

theorem scale_le (hd : 0 < d) : scale d ≤ d :=
  Nat.log2_self_le (by omega)

theorem lt_twice_scale (hd : 0 < d) : d < 2 * scale d := by
  unfold scale
  rw [← Nat.pow_succ']
  exact (Nat.log2_lt (by omega : d ≠ 0)).mp (Nat.lt_succ_self _)

theorem bandScale_pos (b : Nat) : 0 < bandScale b :=
  Nat.two_pow_pos _

theorem bandWidth_pos (b : Nat) : 0 < bandWidth b := by
  unfold bandWidth
  omega

private theorem pow_scale_width (j : Nat) : 2^j ≤ 8 * max 1 (2^j / 8) := by
  by_cases h : j ≤ 3
  · have := Nat.pow_le_pow_right (n := 2) (by decide) h
    omega
  · have hdiv : 8 ∣ 2^j := Nat.pow_dvd_pow 2 (show 3 ≤ j by omega)
    have := Nat.mul_div_cancel' hdiv
    omega

theorem bandScale_le_eight_width (b : Nat) : bandScale b ≤ 8 * bandWidth b :=
  pow_scale_width (b/8)

theorem twice_bandWidth_le (b : Nat) : 2 * bandWidth b ≤ bandScale b + 1 := by
  have := bandScale_pos b
  unfold bandWidth
  omega

theorem bandHi_le (b : Nat) : bandHi b ≤ bandLo b + bandWidth b :=
  Nat.min_le_right _ _

theorem bucket_offset_lt (hd : 0 < d) : (d - scale d) / width d < 8 := by
  have wide : scale d ≤ 8 * width d := pow_scale_width _
  have top := lt_twice_scale hd
  exact (Nat.div_lt_iff_lt_mul (width_pos d)).mpr (by omega)

theorem bucket_lt (hd : 0 < d) : bucket d < 8 * (d.log2 + 1) := by
  have := bucket_offset_lt hd
  unfold bucket
  omega

theorem bucket_div (hd : 0 < d) : bucket d / 8 = d.log2 := by
  unfold bucket
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by decide : 0 < 8),
      Nat.div_eq_of_lt (bucket_offset_lt hd), Nat.zero_add]

theorem bucket_mod (hd : 0 < d) : bucket d % 8 = (d - scale d) / width d := by
  unfold bucket
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (bucket_offset_lt hd)]

theorem bandScale_bucket (hd : 0 < d) : bandScale (bucket d) = scale d := by
  unfold bandScale scale
  rw [bucket_div hd]

theorem bandWidth_bucket (hd : 0 < d) : bandWidth (bucket d) = width d := by
  unfold bandWidth width
  rw [bandScale_bucket hd]

theorem bucket_mem (hd : 0 < d) : bandLo (bucket d) ≤ d ∧ d < bandHi (bucket d) := by
  have hscale := scale_le hd
  have peak := lt_twice_scale hd
  have low := Nat.div_mul_le_self (d - scale d) (width d)
  have high := (Nat.div_lt_iff_lt_mul (width_pos d)).mp
    (Nat.lt_succ_self ((d - scale d) / width d))
  rw [Nat.succ_mul] at high
  unfold bandHi bandLo
  rw [bandScale_bucket hd, bucket_mod hd, bandWidth_bucket hd]
  omega

theorem bucket_eq_of_mem {b : Nat} (hlo : bandLo b ≤ d) (hhi : d < bandHi b) :
    bucket d = b := by
  unfold bandHi at hhi
  unfold bandLo at hlo hhi
  have hb := bandScale_pos b
  have hd : d ≠ 0 := by omega
  have le : b/8 ≤ d.log2 := (Nat.le_log2 hd).mpr (by
    change bandScale b ≤ d
    omega)
  have lt : d.log2 < b/8 + 1 := (Nat.log2_lt hd).mpr (by
    rw [Nat.pow_succ']
    change d < 2 * bandScale b
    omega)
  have exp : d.log2 = b/8 := by omega
  have s : scale d = bandScale b := congrArg (fun i => 2^i) exp
  have wid : width d = bandWidth b := by unfold width bandWidth; rw [s]
  have div : (d - scale d) / width d = b%8 := by
    rw [s, wid]
    apply Nat.div_eq_of_lt_le
    · omega
    rw [Nat.add_mul, Nat.one_mul]
    omega
  unfold bucket
  rw [div]
  omega

theorem log2_mono (ha : 0 < a) (h : a ≤ d) : a.log2 ≤ d.log2 :=
  (Nat.le_log2 (by omega : d ≠ 0)).mpr (Nat.le_trans (scale_le ha) h)

theorem bucket_mono (ha : 0 < a) (h : a ≤ d) : bucket a ≤ bucket d := by
  have le := log2_mono ha h
  have lt := bucket_lt ha
  by_cases eq : a.log2 = d.log2
  · have hscale : scale a = scale d := congrArg (fun i => 2^i) eq
    have hwidth : width a = width d := by unfold width; rw [hscale]
    unfold bucket
    rw [eq, hscale, hwidth]
    exact Nat.add_le_add_left (Nat.div_le_div_right (by omega)) _
  · have : 8 * d.log2 ≤ bucket d := Nat.le_add_right _ _
    omega

theorem bucket_lt_of_double (ha : 0 < a) (h : 2*a ≤ d) : bucket a < bucket d := by
  have le : a.log2 + 1 ≤ d.log2 := (Nat.le_log2 (by omega : d ≠ 0)).mpr (by
    rw [Nat.pow_succ']
    exact Nat.le_trans (Nat.mul_le_mul_left 2 (scale_le ha)) h)
  have := bucket_lt ha
  have low : 8 * d.log2 ≤ bucket d := Nat.le_add_right _ _
  omega

theorem target_delta_le {G i L : Nat} (hL : 0 < L) (h : G < i + 6*L) :
    G/L - i/L ≤ 6 := by
  have h' := Nat.div_le_div_right (c := L) (Nat.le_of_lt h)
  rw [Nat.add_mul_div_right i 6 hL] at h'
  omega

/-! ## Exact 9 + 21 bit layout -/

private def pendingBits : Option Pending → Nat
  | none => 0
  | some p => (p.rank + 1) + 128 * p.residue

private def targetBits : Option Target → Nat
  | none => 0
  | some t => (t.rank + 1) + 128 * (t.delta + 8 * t.units)

private def getPending (v : Nat) : Option Pending :=
  if v%128 = 0 then none else some ⟨v%128-1, v/128⟩

private def getTarget (v : Nat) : Option Target :=
  if v%128 = 0 then none else some ⟨v%128-1, (v/128)%8, v/1024⟩

def Slot.encode (s : Slot) : Nat := pendingBits s.pending + 512 * targetBits s.saved

def Slot.decode (v : Nat) : Slot := ⟨getPending (v%512), getTarget (v/512)⟩

private theorem pending_spec {p : Option Pending} (h : ∀ a, p = some a → a.Valid) :
    pendingBits p < 512 ∧ getPending (pendingBits p) = p := by
  cases p with
  | none => decide
  | some p =>
    obtain ⟨hr, hc⟩ := h p rfl
    rw [pendingBits, getPending]
    refine ⟨by omega, ?_⟩
    rw [ite_eq_right (by omega)]
    cases p
    dsimp only at hr hc
    simp only [Option.some.injEq, Pending.mk.injEq]
    omega

private theorem target_spec {t : Option Target} (h : ∀ a, t = some a → a.Valid) :
    targetBits t < 2097152 ∧ getTarget (targetBits t) = t := by
  cases t with
  | none => decide
  | some t =>
    obtain ⟨hr, hd, hu⟩ := h t rfl
    rw [targetBits, getTarget]
    refine ⟨by omega, ?_⟩
    rw [ite_eq_right (by omega)]
    cases t
    dsimp only at hr hd hu
    simp only [Option.some.injEq, Target.mk.injEq]
    omega

theorem Slot.encode_lt {s : Slot} (hs : s.Valid) : s.encode < 2^30 := by
  have h := (pending_spec hs.1).1
  have h' := (target_spec hs.2).1
  unfold Slot.encode
  omega

theorem Slot.decode_encode {s : Slot} (hs : s.Valid) : Slot.decode s.encode = s := by
  obtain ⟨h, hp⟩ := pending_spec hs.1
  have ht := (target_spec hs.2).2
  unfold Slot.decode Slot.encode
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt h, Nat.zero_add, hp, ht]

@[simp] theorem Slot.empty_valid : ({} : Slot).Valid := by simp [Slot.Valid]

@[simp] theorem Slot.empty_encode : ({} : Slot).encode = 0 := rfl

@[simp] theorem Slot.decode_zero : Slot.decode 0 = {} := rfl

/-! ## A contiguous vector of 30-bit slots

`pack` describes the contents mathematically. The two operations on the
representation use shifts and masks at the bit offset `30*b`. They do not
traverse or rebuild the vector. -/

def pack (slots : Nat → Slot) : Nat → Nat
  | 0 => 0
  | m+1 => pack slots m + 2^(30*m) * (slots m).encode

def readSlot (packed b : Nat) : Slot :=
  Slot.decode ((packed >>> (30*b)) &&& (2^30 - 1))

def writeSlot (packed b : Nat) (s : Slot) : Nat :=
  (packed &&& (2^(30*b)-1)) +
    ((s.encode + ((packed >>> (30*(b+1))) <<< 30)) <<< (30*b))

variable {slots : Nat → Slot} {b m : Nat}

theorem pack_lt (hv : ∀ i, i < m → (slots i).Valid) :
    pack slots m < 2^(30*m) := by
  induction m with
  | zero => simp [pack]
  | succ m ih =>
    have small := ih (fun i hi => hv i (by omega))
    have field := (slots m).encode_lt (hv m (by omega))
    have bound := Nat.mul_le_mul_left (2^(30*m)) field
    rw [Nat.mul_succ] at bound
    rw [pack, Nat.mul_succ, Nat.pow_add]
    omega

private theorem pack_split (slots : Nat → Slot) (b k : Nat) :
    pack slots (b+k) = pack slots b + 2^(30*b) * pack (fun i => slots (b+i)) k := by
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    rw [← Nat.add_assoc, pack, pack, ih, Nat.mul_add 30, Nat.pow_add,
        Nat.mul_add (2^(30*b)), ← Nat.add_assoc, ← Nat.mul_assoc]

private theorem pack_extract (hv : ∀ i, i < m → (slots i).Valid) (hb : b ≤ m) :
    pack slots m / 2^(30*b) = pack (fun i => slots (b+i)) (m-b) ∧
    pack slots m % 2^(30*b) = pack slots b := by
  apply (Nat.div_mod_unique (Nat.two_pow_pos _)).mpr
  exact ⟨(pack_split slots b (m-b)).symm.trans (by rw [Nat.add_sub_of_le hb]),
    pack_lt (fun i hi => hv i (by omega))⟩

theorem readSlot_pack (hv : ∀ i, i < m → (slots i).Valid) (hb : b < m) :
    readSlot (pack slots m) b = slots b := by
  unfold readSlot
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
      (pack_extract hv (Nat.le_of_lt hb)).1]
  have valid (i : Nat) (hi : i < m-b) : (slots (b+i)).Valid := hv _ (by omega)
  have lo := (pack_extract (slots := fun i => slots (b+i)) valid
    (show 1 ≤ m-b by omega)).2
  rw [Nat.mul_one] at lo
  rw [lo]
  simpa [pack] using Slot.decode_encode (hv b hb)

private theorem pack_congr {t : Nat → Slot} (h : ∀ i, i < m → slots i = t i) :
    pack slots m = pack t m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pack, pack, h m (by omega), ih (fun i hi => h i (by omega))]

/-- Updating a field is equivalent to packing the pointwise update. -/
theorem writeSlot_pack (hv : ∀ i, i < m → (slots i).Valid) (hb : b < m) (s : Slot) :
    writeSlot (pack slots m) b s = pack (fun i => if i=b then s else slots i) m := by
  let t (i : Nat) := if i=b then s else slots i
  have unchanged : pack t b = pack slots b := by
    apply pack_congr
    intro i hi
    simp [t, Nat.ne_of_lt hi]
  have high : pack (fun i => t (b+1+i)) (m-(b+1)) =
      pack (fun i => slots (b+1+i)) (m-(b+1)) := by
    apply pack_congr
    intro i _
    simp [t, show b+1+i ≠ b by omega]
  have expanded := pack_split t (b+1) (m-(b+1))
  rw [Nat.add_sub_of_le hb, high, pack, unchanged, show t b = s by simp [t],
      Nat.mul_succ, Nat.pow_add] at expanded
  change writeSlot _ _ _ = pack t m
  unfold writeSlot
  rw [Nat.and_two_pow_sub_one_eq_mod, (pack_extract hv (Nat.le_of_lt hb)).2,
      Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      (pack_extract hv hb).1, expanded, Nat.mul_comm (_ + _), Nat.mul_add,
      Nat.mul_comm (pack _ _) (2^30), ← Nat.mul_assoc, ← Nat.add_assoc]

theorem writeSlot_spec (hv : ∀ i, i < m → (slots i).Valid) (hb : b < m)
    {s : Slot} (hs : s.Valid) {i : Nat} (hi : i < m) :
    readSlot (writeSlot (pack slots m) b s) i = if i=b then s else slots i := by
  rw [writeSlot_pack hv hb]
  exact readSlot_pack (slots := fun j => if j=b then s else slots j) (by
    intro j hj
    split
    · exact hs
    · exact hv j hj) hi

/-- Eight slots for each scale up to and including the scale of `p`. -/
def capacity (p : Nat) := 8 * (p.log2+1)

theorem bucket_lt_capacity {p : Nat} (hd : 0 < d) (h : d ≤ p) :
    bucket d < capacity p := by
  have := log2_mono hd h
  have := bucket_lt hd
  unfold capacity
  omega

/-- The entire table fits in 240 words of `n.log2+1` bits. -/
theorem pack_space {p n : Nat} (hp : 0 < p) (hpn : p ≤ n)
    (hv : ∀ i, i < capacity p → (slots i).Valid) :
    pack slots (capacity p) < 2^(240*(n.log2+1)) := by
  apply Nat.lt_of_lt_of_le (pack_lt hv)
  apply Nat.pow_le_pow_right (by decide)
  have := log2_mono hp hpn
  unfold capacity
  omega

/-! ## Single-slot and contiguous updates against arbitrary old contents -/

private theorem readSlot_bits (v i : Nat) :
    readSlot v i = Slot.decode (v / 2^(30*i) % 2^30) := by
  rw [readSlot, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

private theorem read_low {u v i : Nat} (hi : i < b)
    (h : u % 2^(30*b) = v % 2^(30*b)) : readSlot u i = readSlot v i := by
  have dvd : 2^(30*i)*2^30 ∣ 2^(30*b) := by
    rw [← Nat.pow_add]
    exact Nat.pow_dvd_pow _ (by omega)
  rw [readSlot_bits, readSlot_bits, ← Nat.mod_mul_right_div_self,
      ← Nat.mod_mul_right_div_self, ← Nat.mod_mod_of_dvd u dvd, h, Nat.mod_mod_of_dvd _ dvd]

private theorem read_high {u v i : Nat} (hi : b ≤ i)
    (h : u / 2^(30*b) = v / 2^(30*b)) : readSlot u i = readSlot v i := by
  rw [readSlot_bits, readSlot_bits, show 30*i = 30*b + 30*(i-b) by omega, Nat.pow_add,
      ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

/-- Visit each slot exactly once, from highest to lowest. The accumulator
is initialized to the unchanged high bits of the table. -/
def packLoop (f : Nat → Slot) : Nat → Nat → Nat
  | 0, acc => acc
  | m+1, acc => packLoop f m ((f m).encode + (acc <<< 30))

theorem packLoop_eq (f : Nat → Slot) (m acc : Nat) :
    packLoop f m acc = pack f m + 2^(30*m) * acc := by
  induction m generalizing acc with
  | zero => simp [packLoop, pack]
  | succ m ih =>
    rw [packLoop, ih, pack, Nat.shiftLeft_eq, Nat.mul_add, ← Nat.add_assoc,
        Nat.mul_comm acc, ← Nat.mul_assoc, Nat.mul_succ 30 m, Nat.pow_add]

/-- Replace the `m` lowest slots in one tail-recursive pass over them. -/
def refresh (old : Nat) (f : Nat → Slot) (m : Nat) : Nat :=
  packLoop f m (old >>> (30*m))

private theorem refresh_eq (old : Nat) (f : Nat → Slot) (m : Nat) :
    refresh old f m = pack f m + 2^(30*m) * (old / 2^(30*m)) := by
  rw [refresh, packLoop_eq, Nat.shiftRight_eq_div_pow]

theorem readSlot_refresh {old b m : Nat} {f : Nat → Slot} (hv : ∀ i, i < m → (f i).Valid) :
    readSlot (refresh old f m) b = if b < m then f b else readSlot old b := by
  rw [refresh_eq]
  split
  · next hb =>
    rw [← readSlot_pack hv hb]
    apply read_low hb
    rw [Nat.add_mul_mod_self_left]
  · next hb =>
    apply read_high (Nat.le_of_not_gt hb)
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (pack_lt hv),
        Nat.zero_add]

private theorem writeSlot_eq (old b : Nat) (s : Slot) : writeSlot old b s =
    old % 2^(30*b) + 2^(30*b) * (s.encode + 2^30 * (old / 2^(30*(b+1)))) := by
  rw [writeSlot, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_comm (_ + _), Nat.mul_comm (_ / _)]

private theorem write_high (old b : Nat) {s : Slot} (hs : s.Valid) :
    writeSlot old b s / 2^(30*(b+1)) = old / 2^(30*(b+1)) := by
  have eq : 2^(30*(b+1)) = 2^(30*b) * 2^30 := by rw [Nat.mul_succ, Nat.pow_add]
  rw [writeSlot_eq]
  rw [eq, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)), Nat.zero_add,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (Slot.encode_lt hs),
      Nat.zero_add]

theorem readSlot_writeSlot {old i b : Nat} {s : Slot} (hs : s.Valid) :
    readSlot (writeSlot old b s) i = if i = b then s else readSlot old i := by
  split
  · next he =>
    subst i
    rw [writeSlot_eq, readSlot_bits, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)), Nat.zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Slot.encode_lt hs), Slot.decode_encode hs]
  · next h =>
    by_cases lo : i < b
    · apply read_low lo
      rw [writeSlot_eq, Nat.add_mul_mod_self_left, Nat.mod_mod]
    apply read_high (show b+1 ≤ i by omega)
    exact write_high old b hs

private theorem fits_if_high {old new : Nat} {m b : Nat} (hb : b ≤ m)
    (h : new / 2^(30*b) = old / 2^(30*b)) (ho : old < 2^(30*m)) : new < 2^(30*m) := by
  have eq : 2^(30*m) = 2^(30*(m-b)) * 2^(30*b) := by
    rw [← Nat.pow_add, show 30*(m-b) + 30*b = 30*m by omega]
  rw [eq, ← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)] at ho ⊢
  rwa [h]

theorem writeSlot_lt {old b m : Nat} {s : Slot} (hs : s.Valid) (hb : b < m)
    (ho : old < 2^(30*m)) : writeSlot old b s < 2^(30*m) :=
  fits_if_high hb (write_high old b hs) ho

theorem refresh_lt {old k m : Nat} {f : Nat → Slot}
    (hv : ∀ i, i < k → (f i).Valid) (hk : k ≤ m) (ho : old < 2^(30*m)) :
    refresh old f k < 2^(30*m) := by
  apply fits_if_high hk _ ho
  rw [refresh_eq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (pack_lt hv), Nat.zero_add]

end Leftmost

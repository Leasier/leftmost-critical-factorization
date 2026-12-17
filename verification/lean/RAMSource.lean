import RAMLookup

/-!
# Searching the packed prefix

The loop may return early. A potential consisting of the sum of the
remaining band scales and the number of remaining buckets pays for a
complete reconstruction at every visited bucket.
-/
namespace Leftmost.RAM

open Amortized
namespace Search

structure Frame where
  n : Nat
  pos : Nat
  d : Nat
  table : Nat
  count : Nat

def args (x : Frame) := [x.n,x.pos,x.d,x.table,x.count]

def pre (a : Tape) (x : Frame) : Prop :=
  x.n = a.n ∧ x.pos ≤ a.n ∧ 0 < x.d ∧ x.d ≤ a.n ∧
  Fits a.n 240 x.table ∧ x.count ≤ bucket x.d + 1

def entry (a : Tape) (x : Frame) :=
  nearEntry a.w x.n x.pos x.d (readSlot x.table)

def out (a : Tape) (x : Frame) := optionalPair (pick (entry a x) x.count)

def pot (_ : Tape) (x : Frame) := total bandScale x.count + x.count

def fee (_ : Tape) (x : Frame) := if x.count = 0 then 0 else bandScale (x.count-1)

def step (a : Tape) (x : Frame) : Sum (List Nat) Frame :=
  if x.count = 0 then .inl (optionalPair none)
  else match entry a x (x.count-1) with
    | none => .inr {x with count := x.count-1}
    | some p => .inl (optionalPair (some p))

def bounded : {k : Nat // ∀ a x, pre a x → Bound a.n k (args x)} := by
  refine ⟨240,fun a x hx => ⟨by change 5 ≤ 240; decide,?_⟩⟩
  obtain ⟨hn,hi,hd,dn,t,j⟩ := hx
  have n := Fits.size a.n
  have h := bucket_count hd
  have last := ((Fits.lit a.n 8).mul n).down (show x.count ≤ 8*a.n by omega)
  intro z hz
  simp [args] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact (n.down (Nat.le_of_eq hn)).mono (by decide)
  · exact (n.down hi).mono (by decide)
  · exact (n.down dn).mono (by decide)
  · exact t
  · exact last.mono (by decide)

theorem law : Law pre out pot fee step := by
  intro a x hx
  cases e : x.count with
  | zero => simp [step,e,pot,fee,out,pick]
  | succ b =>
    simp only [step,e,Nat.succ_ne_zero,↓reduceIte,Nat.succ_sub_one,fee,pot,total]
    cases h : entry a x b with
    | none =>
      refine ⟨⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1,hx.2.2.2.2.1,
        Nat.le_trans (show b ≤ x.count by omega) hx.2.2.2.2.2⟩,?_,by dsimp only; omega⟩
      simp only [out,e,pick,h]
      rfl
    | some p => exact ⟨by simp [out,e,pick,h],by omega⟩

theorem scale_le_size {a : Tape} {x : Frame} (hx : pre a x) :
    bandScale (x.count-1) ≤ a.n := by
  obtain ⟨_,_,hd,dn,_,hj⟩ := hx
  apply Nat.le_trans _ (Nat.le_trans (scale_le hd) dn)
  rw [← bandScale_bucket hd]
  exact Nat.pow_le_pow_right (by decide) (show (x.count-1)/8 ≤ bucket x.d/8 by omega)

def body (read : ReadPairImpl) :
    Impl args pre (fun a x => tag args (step a x)) fee := by
  intro k
  apply Can.frame (context args pre fee k) 5 (fun _ => rfl)
  let C := (context args pre fee k).frame 5 (fun _ => rfl)
  have n : Num C (fun i => i.2.n) := Num.reg C 0 (fun _ => rfl)
  have pos : Num C (fun i => i.2.pos) := Num.reg C 1 (fun _ => rfl)
  have d : Num C (fun i => i.2.d) := Num.reg C 2 (fun _ => rfl)
  have t : Num C (fun i => i.2.table) := Num.reg C 3 (fun _ => rfl)
  have j : Num C (fun i => i.2.count) := Num.reg C 4 (fun _ => rfl)
  have n := n.narrow (k := 1) (fun i hi => (Fits.size i.1.n).down (Nat.le_of_eq hi.1.1))
  have pos := pos.narrow (k := 1) (fun i hi => (Fits.size i.1.n).down hi.1.2.1)
  have d := d.narrow (k := 1) (fun i hi => (Fits.size i.1.n).down hi.1.2.2.2.1)
  have j := j.narrow (k := 5) (fun i hi => by
    obtain ⟨_,_,hd,dn,_,le⟩ := hi.1
    have := bucket_count hd
    exact ((Fits.lit i.1.n 8).mul (Fits.size i.1.n)).down (by omega))
  have z := Num.lit C 0
  have o := Num.lit C 1
  have b := j.sub o
  let P (i : Tape × Frame) := i.2.count ≠ 0
  have existsEntry : Can (C.on P) (fun i => optionalPair (entry i.1 i.2 (i.2.count-1))) :=
    Can.near read (n.on P) (pos.on P) (d.on P) (t.on P) (b.on P) (fun _ h => h.1.1.1)
      (fun _ h => scale_le_size h.1.1)
      (Pay.of_le (fun i hi => by
        change bandScale (i.2.count-1) ≤ fee i.1 i.2
        rw [fee,ite_eq_right hi.2]
        exact Nat.le_refl _))
  have stop := z.cons (Can.noPair C)
  have more := o.cons (n.cons (pos.cons (d.cons (t.cons b))))
  have select : Can (C.on P) (fun i =>
      if (optionalPair (entry i.1 i.2 (i.2.count-1))).headD 0 = 1
      then 0 :: optionalPair (entry i.1 i.2 (i.2.count-1))
      else 1 :: args { i.2 with count := i.2.count-1 }) := by
    refine existsEntry.save 3 (fun _ => optionalPair_length _) ?_
    intro D result old
    exact Can.ite ((result.get 0).eq (Num.lit D 1))
      (((Num.lit D 0).cons result).on _) ((old (more.on P)).on _)
  apply Can.congr (Can.ite (j.eq z) (stop.on _) select)
  intro i _
  simp only [step]
  by_cases e : i.2.count = 0
  · rw [ite_eq_left e,ite_eq_left e]
    rfl
  · rw [ite_eq_right e,ite_eq_right e]
    cases entry i.1 i.2 (i.2.count-1) <;> rfl

/-- The selected pair comes from one candidate cell. Its coordinates
fit in index words, even though the search also carries a packed table. -/
def impl (read : ReadPairImpl) : Impl args pre out pot := by
  intro k
  let run := Impl.loop bounded law (body read) k
  refine {run with result := ⟨3,1,?_⟩}
  rintro ⟨a,x⟩ hx
  refine ⟨Nat.le_of_eq (optionalPair_length _), ?_⟩
  change ∀ z ∈ out a x, Fits a.n 1 z
  have zero : Fits a.n 1 0 := Nat.two_pow_pos _
  have one : Fits a.n 1 1 := Fits.lit a.n 1
  unfold out
  cases e : pick (entry a x) x.count with
  | none => simp [optionalPair,zero]
  | some pair =>
    obtain ⟨d,G⟩ := pair
    obtain ⟨b,_,hit⟩ := pick_some e
    have found := (nearEntry_iff.mp hit).1
    obtain ⟨p,_,got⟩ := Option.bind_eq_some_iff.mp found
    have hn : x.n = a.n := hx.1.1
    rw [hn] at got
    have data := (TimedScan.cells_fit a.w a.n b (recoverCell (x.pos / bandScale b) p.residue)).2 d G
    rw [TimedScan.cells_value] at data
    obtain ⟨first,last⟩ := data (List.mem_of_getElem? got)
    have left : Fits a.n 1 d := first
    have right : Fits a.n 1 G := last
    simp [optionalPair,one,left,right]

end Search

variable {I : Type} {C : Ctx I} {n pos d table : I → Nat}

def Can.source (read : ReadPairImpl) (size : Num C n) (cut : Num C pos)
    (weight : Num C d) (bits : Num C table)
    (ok : ∀ i, C.ok i → n i = (C.a i).n ∧ pos i ≤ (C.a i).n ∧
      0 < d i ∧ d i ≤ (C.a i).n ∧ Fits (C.a i).n 240 (table i))
    (pay : Pay C d) :
    Can C (fun i => optionalPair (Leftmost.source (C.a i).w (n i) (pos i) (d i)
      (readSlot (table i)))) := by
  have count := (weight.bucket pay).add (Num.lit C 1)
  apply (Search.impl read).call (C := C)
    (fun i => ⟨n i,pos i,d i,table i,bucket (d i)+1⟩)
    (size.cons (cut.cons (weight.cons (bits.cons count))))
  · intro i hi
    obtain ⟨a,b,c,e,f⟩ := ok i hi
    exact ⟨a,b,c,e,f,Nat.le_refl _⟩
  · obtain ⟨k,h⟩ := pay
    refine ⟨24*k, fun i hi => ?_⟩
    change total bandScale (bucket (d i)+1) + (bucket (d i)+1) ≤ _
    rw [Nat.mul_assoc]
    have pos := (ok i hi).2.2.1
    have := h i hi
    have := pending_span pos
    have := bucket_count pos
    omega

end Leftmost.RAM

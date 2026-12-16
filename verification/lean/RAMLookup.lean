import RAMReadSlot
import RAMCandidateInterface
import RAMQuerySave

/-!
# Decoding, ranking and filtering records

A read pays for the complete list of its band. The predicate on the
returned pair is checked even when the candidate has the correct rank.
-/
namespace Leftmost.RAM

variable {I : Type} {C : Ctx I} {n b cell r d H pos table : I → Nat}

def Can.decode (read : ReadPairImpl) (size : Num C n) (j : Num C b)
    (c : Num C cell) (index : Num C r)
    (hn : ∀ i, C.ok i → n i = (C.a i).n)
    (hb : ∀ i, C.ok i → bandScale (b i) ≤ (C.a i).n)
    (pay : Pay C (fun i => bandScale (b i))) :
    Can C (fun i => optionalPair (Leftmost.decode (C.a i).w (n i) (b i) (cell i) (r i))) := by
  have run := Impl.call read (C := C) (fun i => (n i,b i,cell i,r i))
    (size.cons (j.cons (c.cons index))) (fun i hi => ⟨hn i hi,hb i hi⟩) pay
  exact run.congr (fun _ _ => congrArg optionalPair TimedScan.readPair_value)

def Can.rank (rank : RankCallImpl) (size : Num C n) (weight : Num C d) (endpoint : Num C H)
    (hn : ∀ i, C.ok i → n i = (C.a i).n)
    (hd : ∀ i, C.ok i → 0 < d i ∧ d i ≤ (C.a i).n) (pay : Pay C d) :
    Can C (fun i => optionalRank (rankOf (C.a i).w (n i) (d i) (H i))) := by
  have run := Impl.call rank (C := C) (fun i => (n i,d i,H i))
    (size.cons (weight.cons endpoint)) (fun i hi => ⟨hn i hi,hd i hi⟩) pay
  exact run.congr (fun _ _ => congrArg optionalRank TimedScan.rankCall_value)

def Can.noPair (C : Ctx I) : Can C (fun _ => optionalPair none) :=
  let z := Num.lit C 0
  z.cons (z.cons z)

theorem optionalPair_length (p : Option (Nat × Nat)) : (optionalPair p).length = 3 := by
  cases p <;> rfl

theorem optionalRank_length (r : Option Nat) : (optionalRank r).length = 2 := by
  cases r <;> rfl

def Can.waiting (read : ReadPairImpl) (size : Num C n) (cut : Num C pos)
    (bits : Num C table) (j : Num C b)
    (hn : ∀ i, C.ok i → n i = (C.a i).n)
    (hb : ∀ i, C.ok i → bandScale (b i) ≤ (C.a i).n)
    (pay : Pay C (fun i => bandScale (b i))) :
    Can C (fun i => optionalPair (Leftmost.waiting (C.a i).w (n i) (pos i)
      (readSlot (table i)) (b i))) := by
  have p := bits.pending j
  have curr := cut.div (j.bandScale hb)
  have four := Num.lit C 4
  have c := curr.sub ((((curr.mod four).add four).sub (p.get 2)).mod four)
  have found := Can.decode read size j c (p.get 1) hn hb pay
  apply Can.congr (Can.ite ((p.get 0).eq (Num.lit C 1)) (found.on _) (Can.noPair _))
  intro i _
  simp only [Leftmost.waiting,unpackPending]
  cases (readSlot (table i) (b i)).pending <;> rfl

def Can.near (read : ReadPairImpl) (size : Num C n) (cut : Num C pos)
    (weight : Num C d) (bits : Num C table) (j : Num C b)
    (hn : ∀ i, C.ok i → n i = (C.a i).n)
    (hb : ∀ i, C.ok i → bandScale (b i) ≤ (C.a i).n)
    (pay : Pay C (fun i => bandScale (b i))) :
    Can C (fun i => optionalPair (nearEntry (C.a i).w (n i) (pos i) (d i)
      (readSlot (table i)) (b i))) := by
  have pair := Can.waiting read size cut bits j hn hb pay
  refine pair.save 3 (fun _ => optionalPair_length _) ?_
  intro D found old
  have a := found.get 1
  have low := ((Num.lit D 2).mul a).le (old weight)
  have high := ((Num.lit D 3).mul (old weight)).lt ((Num.lit D 7).mul a)
  apply Can.congr (Can.ite (low.and high) (found.on _) (Can.noPair _))
  intro i _
  simp only [nearEntry]
  cases Leftmost.waiting (C.a i).w (n i) (pos i) (readSlot (table i)) (b i) with
  | none => split <;> rfl
  | some pair =>
    obtain ⟨a,G⟩ := pair
    simp only [optionalPair, List.drop_succ_cons, List.drop_zero, List.headD_cons]
    split <;> rfl

end Leftmost.RAM

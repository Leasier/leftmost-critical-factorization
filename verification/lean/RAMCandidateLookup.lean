import RAMCandidateTable
import RAMScale

/-!
# Reading and ranking entries of candidate cells

The initial register budget bounds even an out-of-range rank. Each
lookup runs one loop on the table, with at most 112 records.
-/

namespace Leftmost.RAM

open TimedScan

private theorem count (w : Nat → Nat) (n b cell : Nat) :
    (cells w n b cell).value.length ≤ 112 := by
  rw [cells_value]
  exact candidates_length ..

def readPair_impl (h : CellsImpl) : ReadPairImpl := by
  intro k
  let C := context (fun x : Request => [x.1, x.2.1, x.2.2.1, x.2.2.2])
    (fun a x => x.1 = a.n ∧ bandScale x.2.1 ≤ a.n)
    (fun _ x => bandScale x.2.1) k
  have n : Num C (fun i => i.2.1) := Num.reg C 0 (fun _ => rfl)
  have b : Num C (fun i => i.2.2.1) := Num.reg C 1 (fun _ => rfl)
  have cell : Num C (fun i => i.2.2.2.1) := Num.reg C 2 (fun _ => rfl)
  have rank : Num C (fun i => i.2.2.2.2) := Num.reg C 3 (fun _ => rfl)
  have table := Impl.call h (fun i : Tape × Request => (i.2.1, i.2.2.1, i.2.2.2.1))
    (n.cons (b.cons cell)) (fun _ hi => hi.1)
    (Pay.of_le (fun _ _ => Nat.le_refl _))
  have prog := Candidate.read table rank (fun _ _ => count ..)
  refine ⟨prog.code, prog.k, prog.ticks, ⟨3, 1, ?_⟩, prog.run⟩
  rintro ⟨a,n,b,c,j⟩ ha
  have eq : n = a.n := ha.1.1
  change (optionalPair ((cells a.w n b c).value[j]?)).length ≤ 3 ∧
    ∀ z ∈ optionalPair ((cells a.w n b c).value[j]?), Fits a.n 1 z
  rw [eq]
  have zero : Fits a.n 1 0 := Nat.two_pow_pos _
  have one : Fits a.n 1 1 := Fits.lit a.n 1
  cases e : (cells a.w a.n b c).value[j]? with
  | none => simp [optionalPair, zero]
  | some p =>
    have hx := (cells_fit a.w a.n b c).2 p.1 p.2 (List.mem_of_getElem? e)
    have first : Fits a.n 1 p.1 := hx.1
    have last : Fits a.n 1 p.2 := hx.2
    simp [optionalPair, one, first, last]

def rankCall_impl (h : CellsImpl) : RankCallImpl := by
  intro k
  let C := context queryArgs
    (fun a x => x.1 = a.n ∧ 0 < x.2.1 ∧ x.2.1 ≤ a.n)
    (fun _ x => x.2.1) k
  have n : Num C (fun i => i.2.1) := Num.reg C 0 (fun _ => rfl)
  have d : Num C (fun i => i.2.2.1) := Num.reg C 1 (fun _ => rfl)
  have H : Num C (fun i => i.2.2.2) := Num.reg C 2 (fun _ => rfl)
  have d := d.narrow (k := 1) (fun i hi => (Fits.size i.1.n).down hi.1.2.2)
  have pay : Pay C (fun i => i.2.2.1) := Pay.of_le (fun _ _ => Nat.le_refl _)
  have le (i) (hi : C.ok i) : bandScale (bucket i.2.2.1) ≤ i.2.2.1 := by
    have pos := hi.1.2.1
    rw [bandScale_bucket pos]
    exact scale_le pos
  -- The bucket and cell computations use the same logarithm.
  have request : Can C (fun i => [i.2.1, bucket i.2.2.1, i.2.2.2 / scale i.2.2.1]) := by
    apply (d.log2 pay).save
    intro D power old
    have size : Num D (fun i => scale i.2.2.1) :=
      power.pow2 ((Small.size D).down (fun _ hi =>
        Nat.le_trans (scale_le hi.1.2.1) hi.1.2.2))
    have eight := Num.lit D 8
    have width := (Num.lit D 1).max (size.div eight)
    have b := (eight.mul power).add (((old d).sub size).div width)
    exact (old n).cons (b.cons ((old H).div size))
  have table := Impl.call h
    (fun i : Tape × Query3 => (i.2.1, bucket i.2.2.1, i.2.2.2 / scale i.2.2.1))
    request
    (fun i hi => ⟨hi.1.1, Nat.le_trans (le i hi) hi.1.2.2⟩) (pay.down le)
  have prog := Candidate.find table d H (fun _ _ => count ..)
  refine ⟨prog.code, prog.k, prog.ticks, ⟨2, 7, ?_⟩, prog.run⟩
  rintro ⟨a,n,d,H⟩ _
  change (optionalRank (rankCall a.w n d H).value).length ≤ 2 ∧
    ∀ z ∈ optionalRank (rankCall a.w n d H).value, Fits a.n 7 z
  rw [rankCall_value]
  have zero : Fits a.n 7 0 := Nat.two_pow_pos _
  have small (z : Nat) (hz : z ≤ 111) : Fits a.n 7 z := (Fits.lit a.n 111).down hz
  have one := small 1 (by decide)
  cases e : rankOf a.w n d H with
  | none => simp [optionalRank, zero]
  | some j =>
    have fit := small j (Nat.le_of_lt_succ (rankOf_spec e).1)
    simp [optionalRank, one, fit]

end Leftmost.RAM

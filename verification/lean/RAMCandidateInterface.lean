import RAMQueryInterface
import RAMGSInterface

/-!
# Machine interfaces for candidate tables

A table is a sequence of consecutive two-word records. Repeated reports
keep their deterministic order. Optional results reserve a tag word,
so a failed search differs from a result at index zero.
-/

namespace Leftmost.RAM

open TimedScan

def pairs (xs : List (Nat × Nat)) : List Nat := xs.flatMap (fun p => [p.1, p.2])

def optionalPair : Option (Nat × Nat) → List Nat
  | none => [0, 0, 0]
  | some (d, H) => [1, d, H]

def optionalRank : Option Nat → List Nat
  | none => [0, 0]
  | some r => [1, r]

def CellsImpl : Type :=
  Impl queryArgs
    (fun a x => x.1 = a.n ∧ bandScale x.2.1 ≤ a.n)
    (fun a x => pairs (cells a.w x.1 x.2.1 x.2.2).value)
    (fun _ x => bandScale x.2.1)

def ReadPairImpl : Type :=
  Impl (fun x : Request => [x.1, x.2.1, x.2.2.1, x.2.2.2])
    (fun a x => x.1 = a.n ∧ bandScale x.2.1 ≤ a.n)
    (fun a x => optionalPair (readPair a.w x.1 x.2.1 x.2.2.1 x.2.2.2).value)
    (fun _ x => bandScale x.2.1)

def RankCallImpl : Type :=
  Impl queryArgs
    (fun a x => x.1 = a.n ∧ 0 < x.2.1 ∧ x.2.1 ≤ a.n)
    (fun a x => optionalRank (rankCall a.w x.1 x.2.1 x.2.2).value)
    (fun _ x => x.2.1)

end Leftmost.RAM

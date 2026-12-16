import RAMCalc
import PrimitiveSpace
import Threshold

/-!
# Machine interfaces of scans and period queries

Preprocessing and the local query return one value. The work counters
serve as budgets in the simulation and occupy no result registers.
The extension used in the main scan pays only for positions reached.
-/

namespace Leftmost.RAM

open PrimitiveOps Window

abbrev Query3 := Nat × Nat × Nat

def queryArgs (x : Query3) : List Nat := [x.1, x.2.1, x.2.2]

def PeriodImpl : Type :=
  Impl (fun n => [n]) (fun a n => n = a.n)
    (fun a n => [(period a.w n).value])
    (fun a n => (period a.w n).work)

def LongestImpl : Type :=
  Impl (fun x : Nat × Nat => [x.1, x.2])
    (fun a x => x.1 = a.n ∧ Least (Period a.w a.n) x.2)
    (fun a x => [(longest a.w x.1 x.2).value])
    (fun a x => (longest a.w x.1 x.2).work)

def LocalPeriodImpl : Type :=
  Impl queryArgs
    (fun a x => x.1 = a.n ∧ Least (Period a.w a.n) x.2.1 ∧ x.2.2 ≤ a.n)
    (fun a x => [(localPeriod a.w x.1 x.2.1 x.2.2).value])
    (fun a x => (localPeriod a.w x.1 x.2.1 x.2.2).work)

def LeftEndImpl : Type :=
  Impl queryArgs (fun a x => x.1 ≤ a.n ∧ x.2.1 + x.2.2 ≤ a.n)
    (fun a x => [leftEnd a.w x.1 x.2.1 x.2.2])
    (fun _ x => x.2.1 - x.1)

def RightEndImpl : Type :=
  Impl queryArgs (fun a x => x.2.2 ≤ x.2.1 ∧ x.2.1 ≤ x.1 ∧ x.1 ≤ a.n)
    (fun a x => [rightEnd a.w x.1 x.2.1 x.2.2])
    (fun _ x => x.1 - x.2.1)

def TestSameImpl : Type :=
  Impl queryArgs (fun a x => x.1 + x.2.2 ≤ a.n ∧ x.2.1 + x.2.2 ≤ a.n)
    (fun a x => [if testSame a.w x.1 x.2.1 x.2.2 then 1 else 0])
    (fun _ x => x.2.2)

def ExtendImpl : Type :=
  Impl queryArgs (fun a x => x.1 = a.n ∧ x.2.1 + x.2.2 ≤ a.n)
    (fun a x => [extend a.w x.1 x.2.1 x.2.2])
    (fun a x => extend a.w x.1 x.2.1 x.2.2 - x.2.1)

end Leftmost.RAM

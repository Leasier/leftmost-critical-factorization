import RAMScale
import Step

/-!
# Record representation in working registers

The algorithm stores the persistent table in a single packed field.
The representations below are temporary register tuples for individual
records, with a separate presence bit.
-/
namespace Leftmost.RAM

def pending : Option Pending → List Nat
  | none => [0,0,0]
  | some p => [1,p.rank,p.residue]

def saved : Option Target → List Nat
  | none => [0,0,0,0]
  | some t => [1,t.rank,t.delta,t.units]

def fresh : Option (Nat × Target) → List Nat
  | none => [0,0,0,0,0]
  | some (b,t) => [1,b,t.rank,t.delta,t.units]

structure Refresh where
  table : Nat
  i : Nat
  q : Nat
  d : Nat
  push : Option Pending
  put : Option (Nat × Target)
  size : Nat

def Refresh.args (x : Refresh) : List Nat :=
  [x.table,x.i,x.q,bucket x.d,x.size] ++ pending x.push ++ fresh x.put

def Refresh.entries (x : Refresh) : Nat → Slot :=
  change x.i x.d x.q (readSlot x.table) x.push x.put

def Refresh.pre (a : Tape) (x : Refresh) : Prop :=
  x.table < 2^(30*capacity a.n) ∧ x.size ≤ capacity a.n ∧
    ∀ b, b < x.size → (x.entries b).Valid

def RefreshImpl : Type :=
  Impl Refresh.args Refresh.pre
    (fun _ x => [refresh x.table x.entries x.size]) (fun _ x => x.size)

def GridImpl : Type :=
  Impl (fun x : Nat × Nat × Nat => [x.1,x.2.1,x.2.2]) (fun _ _ => True)
    (fun _ x => [Amortized.changes x.1 x.2.1 x.2.2])
    (fun _ x => Amortized.changes x.1 x.2.1 x.2.2)

end Leftmost.RAM

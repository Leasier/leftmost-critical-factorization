import RAMCalc
import QuerySpace

/-!
# Machine interface of the exact matcher

A request carries the pattern start and length, then the lower and
exclusive upper bounds on text starts. The result is a tag and three
indices. Fields not in use are zero.
-/

namespace Leftmost.RAM

def summary : Window.Summary → List Nat
  | .empty => [0, 0, 0, 0]
  | .single x => [1, x, 0, 0]
  | .many x y z => [2, x, y, z]

abbrev Request := Nat × Nat × Nat × Nat

def ProbeImpl : Type :=
  Impl (fun x : Request => [x.1, x.2.1, x.2.2.1, x.2.2.2])
    (fun a x => TimedScan.QueryFits a.w a.n x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun a x => summary (PrimitiveOps.probe a.w x.1 x.2.1 x.2.2.1 x.2.2.2).value)
    (fun a x => (PrimitiveOps.probe a.w x.1 x.2.1 x.2.2.1 x.2.2.2).work)

end Leftmost.RAM

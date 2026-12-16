import RAMCandidate
import RAMGS
import RAMQueryScan
import RAMMachineBridge

/-!
# Differential tests for the compiled candidate programs

Drive the stack machine directly and compare its return registers with
the timed reference procedures. The instruction cutoff belongs to the
test harness. Exhaustion and invalid control transfers both fail a test.
-/

namespace Leftmost.RAM.Candidate.Examples

open Machine

private def tables := cells_impl probe_impl leftEnd_impl rightEnd_impl testSame_impl
private def build : Program := (tables 8).program
private def fetch : Program := (readPair_impl tables 8).program
private def locate : Program := (rankCall_impl tables 8).program

private def observe (C : Config) : Nat → State → Option (List Nat)
  | 0, _ => none
  | f+1, s =>
    match C.step s with
    | some u => observe C f u
    | none =>
      match s with
      | ⟨.ret, y, [], [], []⟩ => some y
      | _ => none

private def runCase (p : Program) (w : Nat → Nat) (n : Nat) (xs : List Nat) :=
  observe (p.config (letterEq w) n) 5000000 (start p.code xs)

private def checkCell (w : Nat → Nat) (n b c : Nat) (expected : List (Nat × Nat)) :=
  let result := (TimedScan.cells w n b c).value
  result == expected && runCase build w n [n,b,c] == some (pairs result)

-- Seven equal reports, a two-letter anchor with multiple hits, and
-- two empty cases, one with no possible distance and one off the grid.
#guard checkCell (fun i => i % 2) 9 8 3 (List.replicate 7 (2,7))
#guard checkCell (fun _ => 0) 34 32 1 [(16,18)]
#guard checkCell (fun _ => 0) 9 7 3 []
#guard checkCell (fun _ => 0) 9 8 5000 []

private def constant (_ : Nat) := 0
private def checkRead (r : Nat) :=
  runCase fetch constant 4 [4,0,3,r] ==
    some (optionalPair (TimedScan.readPair constant 4 0 3 r).value)

private def checkRank (H : Nat) :=
  runCase locate constant 4 [4,1,H] ==
    some (optionalRank (TimedScan.rankCall constant 4 1 H).value)

-- The first three records are identical. Index three is already absent.
#guard [0,2,3,5000].all checkRead
#guard [3,1].all checkRank

-- Exercise the standalone table loops at capacity. The last two
-- entries coincide, so the first match must be at index 110.
private def full := (List.range 110).map (fun i => (i,0)) ++ [(1,2),(1,2)]
private def fullRead := (Read.impl 228 228).program
private def fullFind := (Find.impl 228 228).program

#guard runCase fullRead constant 1 (Read.args (111,full)) == some [1,1,2]
#guard runCase fullRead constant 1 (Read.args (112,full)) == some [0,0,0]
#guard runCase fullFind constant 1 (Find.args ⟨(1,2),0,full⟩) == some [1,110]

end Leftmost.RAM.Candidate.Examples

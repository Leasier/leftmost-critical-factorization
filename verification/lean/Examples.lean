import Equality
import Step

/-!
# Regressions for the packed scan

All examples run the Lean definitions by kernel reduction. The concrete
alphabet can be changed without changing the answer by `SamePattern.leftmost`
and correctness of the scan.
-/

namespace Leftmost.Examples

private def word (s : String) : Nat → Char := fun i => s.toList[i]?.getD ' '

theorem endpoints :
    leftmostCut (word "a") 1 = 0 ∧
    leftmostCut (word "aaaa") 4 = 0 ∧
    leftmostCut (word "ab") 2 = 1 := by decide

/-- The first critical cut matters. Both 2 and 4 are critical. -/
theorem two_critical :
    globalPeriod (word "aababb") 6 = 6 ∧
    mu (word "aababb") 6 2 = 6 ∧ mu (word "aababb") 6 4 = 6 ∧
    leftmostCut (word "aababb") 6 = 2 := by decide

/-- The regression from Section 3. A source of weight 3 has a threshold
of weight 10. -/
theorem threshold_example :
    let w := word "aabbabbabaaa"
    globalPeriod w 12 = 10 ∧ repeatLength w 12 10 = 2 ∧
    mu w 12 4 = 3 ∧ extend w 12 4 3 = 6 ∧ reach w 12 3 6 = 7 ∧
    mu w 12 6 = 1 ∧ mu w 12 7 = 10 ∧ leftmostCut w 12 = 7 := by decide

/-- The bound on an ordinary extension is non-strict. At cut 3, the
scan skips cut 4, whose minimum local period is still 2. The strict
bound for an additional target jump starts after the endpoint. -/
theorem ordinary_skip :
    let w := word "00101000"
    let init := initial w 8 6
    globalPeriod w 8 = 6 ∧ init.cut = 3 ∧
    mu w 8 3 = 2 ∧ extend w 8 3 2 = 4 ∧ mu w 8 4 = 2 ∧
    (loop w 8 6 1 init).cut = 5 ∧ leftmostCut w 8 = 5 := by decide

/-! ## A target lookup with nonzero displacement

The middle region repeats `0001 · 0001 · 1`. The non-unit events
`(cut, weight, endpoint)` before the answer are `(6,4,7)`, `(10,9,12)`
and `(15,4,16)`. A unit event separates each consecutive pair.
-/

def sample : Nat → Char := word "11100010001100010001111"

private def after (steps : Nat) :=
  loop sample 23 20 steps (initial sample 23 20)

private def slot (steps : Nat) :=
  readSlot (after steps).table (bucket 4)

theorem sample_trace :
    globalPeriod sample 23 = 20 ∧ repeatLength sample 23 20 = 3 ∧
    (List.range 7).map (fun j => (after j).cut) = [4,6,8,10,13,15,19] ∧
    leftmostCut sample 23 = 19 := by decide

/-- Cut 10 pops the pending record and creates the target. -/
theorem sample_pop :
    (slot 3).pending = some ⟨0,1⟩ ∧
    source sample 23 10 9 (readSlot (after 3).table) = some (4,7) ∧
    (slot 4).pending = none ∧ (slot 4).saved = some ⟨0,1,3⟩ := by decide

/-- At cut 15 the target endpoint 16 is still one cell ahead. The exact
lookup succeeds and jumps three positions. Another endpoint in the same
cell fails the exact pair check. The event itself is recorded on the hit. -/
theorem sample_hit :
    (slot 5).saved = some ⟨0,1,3⟩ ∧ extend sample 23 15 4 = 16 ∧
    jump sample 23 4 16 15 (slot 5).saved = 3 ∧
    jump sample 23 4 17 15 (slot 5).saved = 1 ∧
    (slot 6).pending = some ⟨0,0⟩ := by decide

end Leftmost.Examples

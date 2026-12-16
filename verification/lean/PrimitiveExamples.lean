import CandidateWork
import LocalSearch
import Longest

/-!
# Executable checks for Section 5 and Appendices A–C

Each check uses `decide` on the costed definitions including the streaming
matcher. Matching work uses the normalized charge defined in `Probe`.
-/

namespace Leftmost.PrimitiveExamples

open PrimitiveOps

private def word (s : String) : Nat → Char := fun i => s.toList[i]?.getD ' '

/-- Both predicates of the two-stream intersection matter. For distance 3,
only the first piece matches on `aabaaa`, only the last on `baaaaa`. -/
theorem intersection :
    (twoStream (word "aabaaa") 3 3 2 3).value 3 = false ∧
    (twoStream (word "baaaaa") 3 3 2 3).value 3 = false ∧
    (twoStream (word "aabaab") 3 3 2 3).value 3 = true := by decide

/-- In the first block the starts are 4 and 5. The common template breaks
at `A = 3` and `E = 8`. The match at `E - A = 5` survives the break and
wins. The two unary cases stop at the artificial cap and end of input. -/
theorem block_maximum :
    (blockMax (word "aaabaaaab") 9 4 7 3).value = 4 ∧
    (blockMax (word "aaaaaaaaaa") 10 1 3 2).value = 4 ∧
    (blockMax (word "aaaaaa") 6 3 5 2).value = 3 := by decide

/-- A block of width `L` can have exactly `L` starts. The first block on
`aaaab` doubles the scale to 2. Both starts in `[1,3)` then match `aa`. -/
theorem full_block :
    let w := word "aaaab"
    (period w 5).value = 5 ∧ (blockMax w 5 1 2 1).value = 2 ∧
    (probe w 0 2 1 3).value = .many 1 2 2 ∧ (blockMax w 5 1 3 2).value = 3 := by decide

/-- In the exceptional case the two template breaks have the same
relative offset. Their absolute positions in the word differ by `x`. -/
theorem equal_offsets :
    let w := word "aaabaaaab"
    let A := Window.rightEnd w 6 3 1
    let E := Window.rightEnd w 9 8 1
    A = 3 ∧ E = 8 ∧ E - 5 = A ∧ (direct w 9 5 6).value = 4 := by decide

/-- Cuts 1, 2 and 4 of `ababa` cover the left-external, internal and
right-external cases. The other word has two both-external answers. -/
theorem four_cases :
    (List.range 6).map (fun c => (localPeriod (word "ababa") 5 2 c).value) =
      [1, 2, 2, 2, 2, 1] ∧
    (List.range 7).map (fun c => (localPeriod (word "aababb") 6 6 c).value) =
      [1, 1, 6, 2, 6, 1, 1] := by decide

/-- The Section 3 example exercises the initialization, a unit step,
and a step that terminates at the global period. -/
theorem threshold :
    let w := word "aabbabbabaaa"
    let p := period w 12
    let k := longest w 12 p.value
    let u := localPeriod w 12 p.value 6
    let v := localPeriod w 12 p.value 7
    p.value = 10 ∧ k.value = 2 ∧ u.value = 1 ∧ v.value = 10 ∧
    p.work ≤ 22 * 12 ∧ k.work ≤ 39 * 12 ∧ u.work ≤ 54 ∧ v.work ≤ 54 * 10 := by decide

/-- The candidate lists for the two cells of `Examples.sample` contain
both the original source and its displaced target. -/
theorem displaced :
    let w := word "11100010001100010001111"
    let a := candidateList w 23 4 1 4 5 4
    let b := candidateList w 23 4 1 4 5 16
    (4, 7) ∈ a.value ∧ (4, 16) ∈ b.value ∧
    a.work ≤ 2520 * 4 ∧ b.work ≤ 2520 * 4 := by decide

/-- A secondary power forces a nonzero split, after which the matcher
can keep a period-five suffix across four overlapping occurrences. -/
theorem stripped_pattern :
    let w := fun i : Nat => i % 5 == 4
    let prep := GS.parse w 0 25
    let s := probe w 0 25 0 16
    prep.value.cut = 1 ∧ prep.value.scope.root = 5 ∧
    s.value = .many 0 5 15 ∧ s.work ≤ 67 ∧
    (probe w 0 0 8 12).value = .many 8 9 11 ∧ (probe w 0 25 2 1).value = .empty := by decide

end Leftmost.PrimitiveExamples

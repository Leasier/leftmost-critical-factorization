import Execution

/-!
# A finite read-only input

`findCut?` takes a single array. Empty input lies outside the theorem and
returns `none`. On nonempty arrays any total indexing convention gives
the same answer, even after renaming the letters.
-/

namespace Leftmost
universe u v
variable {α : Type u} {β : Type v} {w : Nat → α} {z : Nat → β} {n p : Nat}

theorem TimedScan.solve_same [DecidableEq α] [DecidableEq β]
    (eq : SamePattern w z n) (hn : 0 < n) :
    (TimedScan.solve w n).value = (TimedScan.solve z n).value :=
  eq.leftmost (globalPeriod_spec w hn) (globalPeriod_spec z hn)
    (TimedScan.solve_correct w hn).1 (TimedScan.solve_correct z hn).1

def arrayWord (a : Array α) (ha : 0 < a.size) (i : Nat) : α :=
  if h : i < a.size then a[i] else a[0]

def findCut? [DecidableEq α] (a : Array α) : Option Nat :=
  if ha : 0 < a.size then some (TimedScan.solve (arrayWord a ha) a.size).value else none

/-- Any word inducing the same equality relation on the array indices can
be used for the specification. The comparison word needs no decidable equality. -/
theorem findCut_correct [DecidableEq α] (a : Array α) (ha : 0 < a.size)
    (same : ∀ i j (hi : i < a.size) (hj : j < a.size), a[i] = a[j] ↔ z i = z j)
    (hp : Least (Period z a.size) p) :
    ∃ c, findCut? a = some c ∧ c < p ∧ Least (Critical z a.size p) c := by
  have eq : SamePattern (arrayWord a ha) z a.size := by
    intro i j hi hj
    simpa only [arrayWord, dite_eq_left hi, dite_eq_left hj] using same i j hi hj
  have spec := (TimedScan.solve_correct (arrayWord a ha) ha).1
  obtain ⟨c, hc⟩ := exists_leftmost hp
  have value := eq.leftmost (globalPeriod_spec _ ha) hp spec hc
  refine ⟨c, by simp only [findCut?, dite_eq_left ha, value], ?_, hc⟩
  obtain ⟨i, hi, crit⟩ := exists_early_critical hp
  exact Nat.lt_of_le_of_lt (hc.2 i crit) hi

theorem findCut_examples :
    findCut? (#[] : Array Nat) = none ∧
    findCut? #[42, 42, 42] = some 0 ∧
    findCut? #[0, 0, 1, 0, 1, 1] = some 2 ∧
    findCut? #[7, 7, 3, 3, 7, 3, 3, 7, 3, 7, 7, 7] = some 7 := by decide

end Leftmost

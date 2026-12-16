import GSScan

/-!
# Exact matching in the executable solver

A probe runs the equality-only matcher directly with a three-index
accumulator. One normalized unit covers up to 26 ticks of the matcher
and summary consumer. We round each call **up** separately. The charge
includes a setup tick and an allowance for one update per possible start.
-/

namespace Leftmost.PrimitiveOps
open Window

universe u
variable {α : Type u} [DecidableEq α] {w : Nat → α}

def probe (w : Nat → α) (p h lo hi : Nat) : Timed Summary :=
  let out := GS.stream w p h lo hi pushHit .empty
  ⟨out.value, (out.work + (hi-lo) + 1 + 25) / 26⟩

theorem probe_spec (w : Nat → α) (p h lo hi : Nat) :
    Valid w p h lo hi (probe w p h lo hi).value := (GS.matcher w).valid p h lo hi

theorem probe_eq (m : Matcher w) (p h lo hi : Nat) :
    (probe w p h lo hi).value = m.run p h lo hi :=
  (probe_spec ..).unique (m.valid ..)

/-- No occurrence list is allocated. The witness records all updates
made by the concrete computation, for the purpose of this bound. -/
theorem probe_covers (w : Nat → α) (p h lo hi : Nat) :
    let out := GS.stream w p h lo hi pushHit .empty
    ∃ xs, SortedStream w p h lo hi xs ∧ (probe w p h lo hi).value = xs.foldl pushHit .empty ∧
      out.work + xs.length + 1 ≤ 26 * (probe w p h lo hi).work := by
  obtain ⟨xs, st, eq⟩ := (GS.stream_spec w p h lo hi pushHit .empty).1
  have := st.length_le
  exact ⟨xs, st, eq, by simp only [probe]; omega⟩

theorem probe_work (w : Nat → α) (p h lo hi : Nat) :
    (probe w p h lo hi).work ≤ 2*h + (hi-lo) + 1 := by
  have := (GS.stream_spec w p h lo hi pushHit .empty).2
  simp only [probe, matchWork] at *
  omega

end Leftmost.PrimitiveOps

import Window

/-!
# Specification of an exact matching request

A match request specifies a length-`h` pattern starting at `p`, and the
half-open interval `[lo,hi)` of possible starts. A nonempty interval uses
a text of length `hi - lo + h - 1`. Only the first two and the last
outputs of the increasing stream have to survive the call.

`matchWork` is a linear allowance in terms of the pattern and text lengths.
`GSScan` proves a bound on a concrete streaming matcher and `Probe` wires it
into the costed procedures. `Window.summarize` is a reference specification.
-/

namespace Leftmost.PrimitiveOps

open Window

universe u v
variable {α : Type u} {w : Nat → α} {p h lo hi i x y z : Nat}

structure Timed (β : Type v) where
  value : β
  work : Nat
  deriving Repr

/-- Contract for the matching primitive. It is enough to retain these three
indices while consuming the sorted stream, regardless of window width. -/
structure Matcher (w : Nat → α) where
  run : Nat → Nat → Nat → Nat → Summary
  valid : ∀ p h lo hi, Valid w p h lo hi (run p h lo hi)

/-- Any two exact backends give identical summaries, hence are interchangeable
in all clients below. -/
theorem Matcher.unique (a b : Matcher w) : a = b := by
  have e : a.run = b.run := by
    funext p h lo hi
    exact Valid.unique (a.valid p h lo hi) (b.valid p h lo hi)
  cases a
  cases b
  simp_all

def matchWork (h lo hi : Nat) := 2 * h + (hi - lo) + 1

def Matcher.call (m : Matcher w) (p h lo hi : Nat) : Timed Summary :=
  ⟨m.run p h lo hi, matchWork h lo hi⟩

/-- Evaluate the specification by bounded searches, for comparison. -/
def reference [DecidableEq α] (w : Nat → α) : Matcher w :=
  ⟨summarize w, summarize_spec w⟩

/-- Test an offset in constant work using the short-window progression. -/
def contains (s : Summary) (i : Nat) : Bool :=
  match s with
  | .empty => false
  | .single x => decide (i = x)
  | .many x y z => decide (x ≤ i ∧ i ≤ z ∧ (i - x) % (y - x) = 0)

theorem contains_spec {s : Summary} (hs : Valid w p h lo hi s)
    (hw : hi ≤ lo + h) (i : Nat) :
    contains s i = true ↔ Hit w p h lo hi i := by
  cases s with
  | empty => simp [contains, hs i]
  | single x =>
    simp only [contains, decide_eq_true_eq]
    exact ⟨fun e => e.symm ▸ hs.1, hs.2 _⟩
  | many x y z =>
    simp only [contains, decide_eq_true_eq]
    exact ((short_window hs hw).2.2 i).symm

/-- Keep the minimum reported distance from a stream enumerating starts.
The distance map is increasing for a forward search and decreasing for
a reversed search. In either case one of the two endpoints suffices. -/
def bestHit (s : Summary) (f : Nat → Nat) (fallback : Nat) : Nat :=
  match s with
  | .empty => fallback
  | .single x => f x
  | .many x _ z => min (f x) (f z)

theorem bestHit_spec {s : Summary} (hs : Valid w p h lo hi s) (f : Nat → Nat)
    (ends : ∀ a b c, a ≤ b → b ≤ c → min (f a) (f c) ≤ f b) (fallback : Nat) :
    (bestHit s f fallback = fallback ∨
       ∃ t, Hit w p h lo hi t ∧ bestHit s f fallback = f t) ∧
    ∀ i, Hit w p h lo hi i → bestHit s f fallback ≤ f i := by
  cases s with
  | empty => exact ⟨.inl rfl, fun i hi => False.elim (hs i hi)⟩
  | single x =>
    refine ⟨.inr ⟨x, hs.1, rfl⟩, ?_⟩
    intro i hi
    rw [hs.2 i hi]
    exact Nat.le_refl _
  | many x y z =>
    refine ⟨.inr ?_, ?_⟩
    · rcases Nat.le_total (f x) (f z) with e | e
      · exact ⟨x, hs.first, Nat.min_eq_left e⟩
      · exact ⟨z, hs.last, Nat.min_eq_right e⟩
    · exact fun i hi => ends x i z (hs.least i hi) (hs.greatest i hi)

end Leftmost.PrimitiveOps

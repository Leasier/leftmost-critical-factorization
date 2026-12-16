import Leftmost

/-!
# Occurrences in a short window (Lemma 5.2)

The proof uses only three overlapping occurrences at a time. Reflecting the
middle start between the two outer starts gives another occurrence. In
particular, the gap between the first two starts can be subtracted from
every later start. This gives both directions of the progression test
without appealing to a separate periodicity theorem.
-/

namespace Leftmost.Window

universe u
variable {α : Type u} {w : Nat → α} {p h lo hi x y z t : Nat}

/-- Equality of two length-`h` factors. The caller supplies the end bounds. -/
def Same (w : Nat → α) (a b h : Nat) : Prop :=
  ∀ i, i < h → w (a + i) = w (b + i)

instance [DecidableEq α] (w : Nat → α) (a b h : Nat) :
    Decidable (Same w a b h) := by
  unfold Same
  infer_instance

/-- A hit of the pattern at `p` with start in `[lo,hi)`. -/
def Hit (w : Nat → α) (p h lo hi x : Nat) : Prop :=
  lo ≤ x ∧ x < hi ∧ Same w p x h

/-- The first, second and last hits. The second and last may coincide. -/
structure Span (w : Nat → α) (p h lo hi x y z : Nat) : Prop where
  first : Hit w p h lo hi x
  second : Hit w p h lo hi y
  last : Hit w p h lo hi z
  lt : x < y
  least : ∀ i, Hit w p h lo hi i → x ≤ i
  next : ∀ i, Hit w p h lo hi i → x < i → y ≤ i
  greatest : ∀ i, Hit w p h lo hi i → i ≤ z

/-- Overlapping copies force a period on the pattern. -/
theorem overlap (hx : Same w p x h) (hy : Same w p y h) (hxy : x ≤ y)
    (i : Nat) (hi : i + (y - x) < h) :
    w (p + i) = w (p + (i + (y - x))) := by
  rw [hy i (by omega), hx _ hi, show x + (i + (y - x)) = y + i by omega]

theorem reflected (hx : Hit w p h lo hi x) (hy : Hit w p h lo hi y)
    (hz : Hit w p h lo hi z) (hxy : x < y) (hyz : y ≤ z) (hw : hi ≤ lo + h) :
    Hit w p h lo hi (z - (y - x)) := by
  have hxl := hx.1
  have hzr := hz.2.1
  refine ⟨by omega, by omega, ?_⟩
  intro i hi'
  by_cases e : i + (z - y) < h
  · rw [overlap hy.2.2 hz.2.2 hyz i e, hx.2.2 _ e,
        show x + (i + (z - y)) = z - (y - x) + i by omega]
  · have h := overlap hx.2.2 hy.2.2 (by omega) (i - (y - x)) (by omega)
    rw [show i - (y - x) + (y - x) = i by omega, hz.2.2 _ (by omega),
        show z + (i - (y - x)) = z - (y - x) + i by omega] at h
    exact h.symm

private theorem divides_gap (s : Span w p h lo hi x y z) (hw : hi ≤ lo + h)
    (ht : Hit w p h lo hi t) : (y - x) ∣ t - x := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases e : t = x
    · subst t
      rw [Nat.sub_self]
      exact Nat.dvd_zero _
    have hxy := s.lt
    have hxt := s.least t ht
    have hyt := s.next t ht (by omega)
    have ht' := reflected s.first s.second ht hxy hyt hw
    have d := Nat.dvd_add (ih _ (by omega) ht') (Nat.dvd_refl (y - x))
    rwa [show t - (y - x) - x + (y - x) = t - x by omega] at d

private theorem fill_gap (s : Span w p h lo hi x y z) (hw : hi ≤ lo + h)
    (ht : x ≤ t) (hd : (y - x) ∣ t - x)
    (b : Nat) (hb : Hit w p h lo hi b) (htb : t ≤ b) : Hit w p h lo hi t := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases e : b = t
    · exact e ▸ hb
    have hxy := s.lt
    have dist := Nat.le_of_dvd (by omega : 0 < b - x - (t - x))
      (Nat.dvd_sub (divides_gap s hw hb) hd)
    have hb' := reflected s.first s.second hb hxy (by omega) hw
    exact ih _ (by omega) hb' (by omega)

/-- The progression includes every hit and contains no non-hit. -/
theorem short_window (s : Span w p h lo hi x y z) (hw : hi ≤ lo + h) :
    0 < y - x ∧ y - x < h ∧
    ∀ t, Hit w p h lo hi t ↔ x ≤ t ∧ t ≤ z ∧ (t - x) % (y - x) = 0 := by
  have hxy := s.lt
  have hxl := s.first.1
  have hyr := s.second.2.1
  refine ⟨by omega, by omega, ?_⟩
  intro t
  constructor
  · intro ht
    exact ⟨s.least _ ht, s.greatest _ ht, Nat.mod_eq_zero_of_dvd (divides_gap s hw ht)⟩
  · rintro ⟨hx, hz, hd⟩
    exact fill_gap s hw hx (Nat.dvd_of_mod_eq_zero hd) z s.last hz

end Leftmost.Window

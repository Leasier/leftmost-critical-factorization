import Matching

/-!
# Periods used by an equality-only Galil–Seiferas matcher

We use fourth powers. A root is interesting at the current start when four
copies fit. The least such root controls a whole range of safe shifts.
All statements are about finite intervals. The alphabet is arbitrary.
-/

namespace Leftmost.GS

open Window PrimitiveOps

universe u
variable {α : Type u} {w : Nat → α} {a b x n m i d e r q : Nat}

/-- Period comparisons on the half-open interval `[a,a+n)`. -/
def Band (w : Nat → α) (a n d : Nat) : Prop :=
  ∀ i, a ≤ i → i + d < a + n → w i = w (i+d)

theorem Band.sub (h : Band w a n d) (lo : a ≤ b) (hi : b+m ≤ a+n) :
    Band w b m d :=
  fun i left right => h i (by omega) (by omega)

theorem Band.copy (h : Band w a n d) (l : a ≤ b) (u : b + m + d ≤ a+n) :
    Same w b (b+d) m := by
  intro t ht
  rw [show b+d+t = b+t+d by omega]
  exact h _ (by omega) (by omega)

theorem Band.transfer (s : Same w a b n) (len : m ≤ n) (h : Band w a m d) :
    Band w b m d := by
  intro i lo hi
  have first := s (i-b) (by omega)
  have last := s (i+d-b) (by omega)
  rw [show b+(i-b) = i by omega] at first
  rw [show b+(i+d-b) = i+d by omega, show a+(i+d-b) = a+(i-b)+d by omega] at last
  exact first.symm.trans ((h _ (by omega) (by omega)).trans last)

theorem Band.of_overlap (left : Same w a b n) (right : Same w a x n) (le : b ≤ x) :
    Band w a n (x-b) := by
  intro i lo hi
  have eq := overlap left right le (i-a) (by omega)
  rwa [show a+(i-a) = i by omega, show a+(i-a+(x-b)) = i+(x-b) by omega] at eq

theorem Band.of_copy (h : Same w a (a+d) q) : Band w a (d+q) d := by
  intro i lo hi
  have e := h (i-a) (by omega)
  rwa [show a+(i-a) = i by omega, show a+d+(i-a) = i+d by omega] at e

/-- A full period of `d` valid `e`-comparisons determines every
`e`-comparison inside a `d`-periodic interval. -/
theorem Band.extend (h : Band w a n d) (hd : 0 < d) (l : a ≤ x)
    (u : x+d+e ≤ a+n) (seed : Band w x (d+e) e) : Band w a n e := by
  have right : Band w x (a+n-x) e := by
    intro i lo hi
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases inside : i < x+d
      · exact seed _ lo (by omega)
      have t := ih (i-d) (by omega) (by omega) (by omega)
      have s := h (i-d) (by omega) (by omega)
      have f := h (i-d+e) (by omega) (by omega)
      rw [show i-d+d = i by omega] at s
      rw [show i-d+e+d = i+e by omega] at f
      exact s.symm.trans (t.trans f)
  intro i lo hi
  induction diff : x-i using Nat.strongRecOn generalizing i with
  | ind k ih =>
    by_cases left : i < x
    · have t := ih (x-(i+d)) (by omega) (i+d) (by omega) (by omega) rfl
      have f := h (i+e) (by omega) (by omega)
      rw [show i+e+d = i+d+e by omega] at f
      exact (h i lo (by omega)).trans (t.trans f.symm)
    exact right i (by omega) (by omega)

/-- A candidate period whose first four copies fit. -/
structure Power (w : Nat → α) (a n r : Nat) : Prop where
  pos : 0 < r
  fits : 4*r ≤ n
  band : Band w a (4*r) r

/-- Three copies whose square has no smaller period. This is the only
information retained mathematically about an earlier, larger period. -/
structure Triple (w : Nat → α) (a d : Nat) : Prop where
  pos : 0 < d
  band : Band w a (3*d) d
  least : ∀ e, 0 < e → Band w a (2*d) e → d ≤ e

/-- One interesting root and the length of its entire periodic prefix.
Two zeros denote an empty scope. -/
structure Scope where
  root : Nat
  extent : Nat
  deriving Repr, DecidableEq

variable {s : Scope}

structure First (w : Nat → α) (a n : Nat) (s : Scope) : Prop where
  power : Power w a n s.root
  least : ∀ e, Power w a n e → s.root ≤ e
  lower : 4*s.root ≤ s.extent
  upper : s.extent ≤ n
  band : Band w a s.extent s.root
  maximal : ∀ m, m ≤ n → Band w a m s.root → m ≤ s.extent

def Active (w : Nat → α) (a n : Nat) (s : Scope) : Prop :=
  s = ⟨0,0⟩ ∨ First w a n s

/-- No fourth power with period below `d` needs an additional scope. -/
def Clear (w : Nat → α) (a n : Nat) (s : Scope) (d : Nat) : Prop :=
  ∀ e, Power w a n e → e < d → e + s.root ≤ s.extent

/-- A fourth power first found beyond a known scope. The zero scope
finds the shortest fourth power. -/
structure Found (w : Nat → α) (a n : Nat) (s : Scope) (d : Nat) : Prop where
  power : Power w a n d
  beyond : s.extent < d+s.root
  clear : Clear w a n s d

theorem First.triple (f : First w a n s) : Triple w a s.root := by
  have r := f.power.pos
  have l := f.lower
  refine ⟨r, f.band.sub (by omega) (by omega), ?_⟩
  intro e he se
  apply Nat.le_of_not_gt
  intro bad
  have pe := f.band.extend r (Nat.le_refl a) (e := e) (by omega)
    (se.sub (by omega) (by omega))
  exact Nat.not_le_of_gt bad (f.least e
    ⟨he, by have := f.upper; omega, pe.sub (by omega) (by omega)⟩)

def InScope (s : Scope) (q : Nat) : Prop :=
  0 < s.root ∧ 2*s.root ≤ q ∧ q ≤ s.extent

instance (s : Scope) (q : Nat) : Decidable (InScope s q) := by
  unfold InScope
  infer_instance

/-- The length of every prefix with a small period lies in the known
scope, provided the period search has already ruled out that size. -/
theorem Clear.covers (c : Clear w a n s d) (active : Active w a n s)
    (hq : q ≤ n) (he : 0 < e) (tested : e < d) (small : 4*e ≤ q)
    (per : Band w a q e) : InScope s q := by
  have pe : Power w a n e := ⟨he, by omega, per.sub (by omega) (by omega)⟩
  have within := c e pe tested
  rcases active with h | f
  · subst s
    simp only at within
    omega
  have r := f.least e pe
  refine ⟨f.power.pos, by omega, f.maximal q hq ?_⟩
  exact per.extend he (Nat.le_refl a) (by omega) (f.band.sub (by omega) (by omega))

theorem Found.triple (h : Found w a n s d) (active : Active w a n s) :
    Triple w a d := by
  have p := h.power
  have pos := p.pos
  have fit := p.fits
  refine ⟨pos, p.band.sub (by omega) (by omega), ?_⟩
  intro e he pe
  apply Nat.le_of_not_gt
  intro bad
  have full := p.band.extend pos (Nat.le_refl a) (e := e) (by omega)
    (pe.sub (by omega) (by omega))
  have cover := h.clear.covers active fit he bad (by omega) full
  have large := h.beyond
  obtain ⟨_, _, _⟩ := cover
  omega

/-- The part to move and the matched length retained after moving. -/
structure Shift where
  step : Nat
  keep : Nat
  deriving Repr

def move (s : Scope) (q : Nat) : Shift :=
  if InScope s q then ⟨s.root, q-s.root⟩ else ⟨q/4+1, 0⟩

/-- Common shift contract for the pattern self-search and the text scan.
The fourth inequality amortizes the comparisons in either case. -/
structure Safe (w : Nat → α) (a q : Nat) (t : Shift) : Prop where
  pos : 0 < t.step
  size : t.step + t.keep ≤ q+1
  kept : t.keep ≤ q
  work : q+1 ≤ 5*t.step + t.keep
  least : ∀ e, 0 < e → Band w a q e → t.step ≤ e
  reuse : ∀ b, Same w a b q → Same w a (b+t.step) t.keep

theorem safe (active : Active w a n s) (clear : Clear w a n s d)
    (len : q ≤ n) (tested : q < 4*d) : Safe w a q (move s q) := by
  unfold move
  split
  · rename_i inside
    obtain ⟨pos, lo, hi⟩ := inside
    rcases active with h | f
    · subst s
      exact False.elim (Nat.lt_irrefl 0 pos)
    refine ⟨pos, ?_, ?_, ?_, ?_, ?_⟩
    · change s.root + (q-s.root) ≤ q+1
      omega
    · exact Nat.sub_le _ _
    · change q+1 ≤ 5*s.root + (q-s.root)
      omega
    · intro e he p
      exact f.triple.least e he (p.sub (by omega) (by omega))
    · intro b copy i lt
      change i < q-s.root at lt
      have eq := f.band.copy (Nat.le_refl a) (m := q-s.root) (by omega) i lt
      rw [Nat.add_assoc] at eq
      change w (a+i) = w (b+s.root+i)
      rw [Nat.add_assoc]
      exact eq.trans (copy _ (by omega))
  · rename_i outside
    refine ⟨Nat.succ_pos _, ?_, Nat.zero_le _, ?_, ?_, ?_⟩
    · change q/4+1+0 ≤ q+1
      omega
    · change q+1 ≤ 5*(q/4+1)+0
      omega
    · intro e he p
      change q/4+1 ≤ e
      apply Nat.le_of_not_gt
      intro bad
      exact outside (clear.covers active len he (by omega) (by omega) p)
    · exact fun _ _ i hi => False.elim (Nat.not_lt_zero i hi)

end Leftmost.GS

import GSPath
import GSSearch

/-!
# Linear preprocessing for the matcher

Find the first fourth power and extend its run. If its root is still below
the latest second period, strip that run immediately. Otherwise search for
a new second period and strip only on success. The first searches are paid
for by the stripped lengths, the second by geometric growth of their roots.
-/

namespace Leftmost.GS

open Window PrimitiveOps

universe u
variable {α : Type u} {w : Nat → α} {a b x n m i d e r q : Nat}

variable {s : Scope} {p h u k cost fuel : Nat}

/-- The only pattern data retained by the text search. -/
structure Split where
  cut : Nat
  scope : Scope
  deriving Repr, DecidableEq

/-- All small periods of prefixes of the search suffix use one scope.
The omitted prefix is short relative to that suffix and, if there is a
root, to the root as well. -/
structure Prepared (w : Nat → α) (p h : Nat) (v : Split) : Prop where
  short : v.cut ≤ h-v.cut
  small : 0 < v.scope.root → v.cut ≤ 2*v.scope.root
  active : Active w (p+v.cut) (h-v.cut) v.scope
  clear : Clear w (p+v.cut) (h-v.cut) v.scope (h-v.cut+1)
  fits : v.cut ≤ h

private theorem first_of_found (h : Found w a n ⟨0,0⟩ r) {l : Timed Nat}
    (prefixes : Common w a (a+r) (n-r) (3*r) 0 l) :
    First w a n ⟨r, r+l.value⟩ := by
  have pos := h.power.pos
  have fits := h.power.fits
  have lo := prefixes.lower
  have hi := prefixes.upper
  refine ⟨h.power, ?_, show 4*r ≤ r+l.value by omega, show r+l.value ≤ n by omega,
    Band.of_copy prefixes.copy, ?_⟩
  · intro e p
    change r ≤ e
    apply Nat.le_of_not_gt
    intro earlier
    have zero : e+0 ≤ 0 := h.clear e p earlier
    have := p.pos
    omega
  · intro m bound per
    change m ≤ r+l.value
    change Band w a m r at per
    by_cases shorter : m < r
    · omega
    have copy := per.copy (Nat.le_refl a) (m := m-r) (by omega)
    have := prefixes.best _ (by omega) copy
    omega

variable [DecidableEq α]

/-- Extend past the four copies already checked by the first search. -/
def front (w : Nat → α) (a n : Nat) : Timed Scope :=
  let f := roots w a n ⟨0,0⟩
  if f.value = 0 then ⟨⟨0,0⟩, f.work⟩
  else
    let l := common w a (a+f.value) (n-f.value) (3*f.value)
    ⟨⟨f.value, f.value+l.value⟩, f.work+l.work⟩

theorem front_spec (w : Nat → α) (a n : Nat) :
    let out := front w a n
    (out.value = ⟨0,0⟩ ∧ Clear w a n ⟨0,0⟩ (n+1) ∧ out.work ≤ 11*(n+1)) ∨
    (First w a n out.value ∧ out.work ≤ 4*out.value.extent) := by
  have result := roots_spec (w := w) (a := a) (n := n) (s := ⟨0,0⟩) (.inl rfl)
  simp only [front]
  generalize roots w a n ⟨0,0⟩ = f at *
  rcases result with ⟨zero, clear, work⟩ | ⟨found, work⟩
  · rw [ite_eq_left zero]
    exact .inl ⟨rfl, clear, work⟩
  · have power := found.power
    have pos := power.pos
    have fit := power.fits
    rw [ite_eq_right (Nat.ne_of_gt pos)]
    let l := common w a (a+f.value) (n-f.value) (3*f.value)
    have pre : Common w a (a+f.value) (n-f.value) (3*f.value) 0 l :=
      common_spec (power.copy (Nat.le_refl _)) (by omega)
    refine Or.inr ⟨first_of_found found pre, ?_⟩
    change f.work+l.work ≤ 4*(f.value+l.value)
    have := pre.ticks
    have := pre.lower
    omega

def parseLoop (w : Nat → α) (p h u k cost fuel : Nat) : Timed Split :=
  match fuel with
  | 0 => ⟨⟨u, ⟨0,0⟩⟩, cost+1⟩
  | f+1 =>
    let b := front w (p+u) (h-u)
    let t := cost+b.work+1
    if b.value.root = 0 then ⟨⟨u, b.value⟩, t⟩
    else if b.value.root < k then
      parseLoop w p h (u+strip b.value) k t f
    else
      let d := roots w (p+u) (h-u) b.value
      if d.value = 0 then ⟨⟨u, b.value⟩, t+d.work⟩
      else parseLoop w p h (u+strip b.value) d.value (t+d.work) f

def parse (w : Nat → α) (p h : Nat) : Timed Split :=
  parseLoop w p h 0 0 0 (h+1)

/-- The potential bounds already executed work using just the two
monotone indices `u` and `k`. -/
private structure Parsing (w : Nat → α) (p h u k cost fuel : Nat) : Prop where
  ready : Ready w p h u k
  spent : cost ≤ 21*u+17*k
  enough : h < u+fuel

private theorem parseLoop_spec (state : Parsing w p h u k cost fuel) :
    let out := parseLoop w p h u k cost fuel
    Prepared w p h out.value ∧ out.work ≤ 24*(h+1) := by
  induction fuel generalizing u k cost with
  | zero =>
    have := state.ready.size
    have := state.enough
    omega
  | succ fuel ih =>
    obtain ⟨short, guard, fits⟩ := state.ready.size
    have spent := state.spent
    have enough := state.enough
    have frontOk := front_spec w (p+u) (h-u)
    simp only [parseLoop]
    generalize front w (p+u) (h-u) = b at *
    rcases frontOk with ⟨empty, clear, time⟩ | ⟨first, time⟩
    · rw [empty, ite_eq_left rfl]
      refine ⟨⟨show u ≤ h-u by omega, ?_, .inl rfl, clear, fits⟩, ?_⟩
      · exact fun h => False.elim (Nat.lt_irrefl 0 h)
      · change cost+b.work+1 ≤ 24*(h+1)
        omega
    have pos := first.power.pos
    rw [ite_eq_right (Nat.ne_of_gt pos)]
    obtain ⟨len, _, upper⟩ := first.strip_size
    split
    · rename_i small
      exact ih ⟨state.ready.short first small, by omega, by omega⟩
    · rename_i large
      have second := roots_spec (show Active w (p+u) (h-u) b.value from .inr first)
      generalize roots w (p+u) (h-u) b.value = d at *
      rcases second with ⟨zero, clear, fee⟩ | ⟨found, fee⟩
      · rw [ite_eq_left zero]
        refine ⟨⟨show u ≤ h-u by omega, ?_, .inr first, clear, fits⟩, ?_⟩
        · exact fun _ => show u ≤ 2*b.value.root by omega
        · change cost+b.work+1+d.work ≤ 24*(h+1)
          have := first.upper
          omega
      · rw [ite_eq_right (Nat.ne_of_gt found.power.pos)]
        obtain ⟨growth, ready⟩ := state.ready.next first (by omega) found
        exact ih ⟨ready, by omega, by omega⟩

theorem parse_spec (w : Nat → α) (p h : Nat) :
    Prepared w p h (parse w p h).value ∧ (parse w p h).work ≤ 24*(h+1) :=
  parseLoop_spec ⟨.inl ⟨rfl, rfl⟩, by omega, by omega⟩

end Leftmost.GS

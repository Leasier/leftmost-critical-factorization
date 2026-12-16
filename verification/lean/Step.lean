import Pending
import TargetAvailability
import Resources

/-!
# One transition of the packed scan (Algorithm 1)

The persistent state is a cut and one packed natural number. Candidate lists
are reconstructed only for pending slots in the inspected prefix, the current
lookups, and possibly the new target. The slot refresh itself performs no
candidate searches. All positions and event weights in proof witnesses are
absent from the state.
-/

namespace Leftmost
universe u
variable {α : Type u} [DecidableEq α]

structure State where
  cut : Nat
  table : Nat
  deriving Repr, DecidableEq

def advance (w : Nat → α) (n i D H : Nat) (s : Slots) : Nat :=
  H + jump w n D H i (s (bucket D)).saved

def pushPending (w : Nat → α) (n D H : Nat) : Option Pending :=
  if 1 < D then record w n D H else none

def install (w : Nat → α) (n i D H q : Nat) (src : Option (Nat × Nat)) :
    Option (Nat × Target) :=
  match src with
  | none => none
  | some (a,G) => (makeTarget w n a G i D H q).map fun t => (bucket a, t)

def updateSaved (i q b : Nat) (prev : Option Target) (fresh : Option (Nat × Target)) :=
  match fresh with
  | some (c,t) => if b = c then some t else moveTarget b i q prev
  | none => moveTarget b i q prev

def updatePending (D b : Nat) (prev new : Option Pending) :=
  if bucket D < b then prev else if b = bucket D then new else none

def change (i D q : Nat) (s : Slots) (new : Option Pending)
    (fresh : Option (Nat × Target)) (b : Nat) : Slot :=
  ⟨updatePending D b (s b).pending new, updateSaved i q b (s b).saved fresh⟩

def updateSize (p i D q : Nat) :=
  max (bucket D + 1) (8 * Amortized.changes i q (p.log2 + 1))

/-- The nonterminal step. `D` has already been obtained from the local-period
query. The candidate ranks are computed once, before traversing the slots. -/
def step (w : Nat → α) (n p i table D : Nat) : State :=
  let s := readSlot table
  let src := source w n i D s
  let H := extend w n i D
  let q := advance w n i D H s
  let new := pushPending w n D H
  let fresh := install w n i D H q src
  let changed := change i D q s new fresh
  ⟨q, refresh table changed (updateSize p i D q)⟩

def initial (w : Nat → α) (n p : Nat) : State :=
  ⟨if p = 1 then 0 else repeatLength w n p + 1, 0⟩

/-- A tail-recursive evaluator. The correctness proof will show that `n`
iterations suffice and that execution returns at the equality test. -/
def loop (w : Nat → α) (n p : Nat) : Nat → State → State
  | 0, s => s
  | fuel+1, s =>
    let d := mu w n s.cut
    if d = p then s else loop w n p fuel (step w n p s.cut s.table d)

def runPacked (w : Nat → α) (n p : Nat) := loop w n p n (initial w n p)

def leftmostCut (w : Nat → α) (n : Nat) :=
  (runPacked w n (globalPeriod w n)).cut

end Leftmost

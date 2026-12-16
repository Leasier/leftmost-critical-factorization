import FetchWork
import LocalSearch
import Step

/-!
# Costed evaluation of a packed transition

Candidate computations, the source search and the local-period query carry
the work charges of their refined implementations. Each comparison of the
ordinary extension, each grid level inspected and each slot rewritten costs
one unit. Bounded record arithmetic and branching are grouped into a unit
per block. Matching contributes the normalized ticks of the concrete
Galil–Seiferas stream defined in `Probe`.
-/

namespace Leftmost.TimedScan

open PrimitiveOps Amortized

universe u
variable {α : Type u} [DecidableEq α] {w : Nat → α}
variable {n p i d H q table : Nat}

def jumpCall (w : Nat → α) (n d H i : Nat) (saved : Option Target) : Timed Nat :=
  match saved with
  | none => ⟨1, 1⟩
  | some t =>
    if 1 < d ∧ i / scale d + t.delta = H / scale d then
      let pair := readPair w n (bucket d) (H / scale d) t.rank
      let len := if pair.value = some (d,H) then max 1 (t.units * quantum d) else 1
      ⟨len, pair.work + 1⟩
    else ⟨1, 1⟩

theorem jumpCall_value {saved : Option Target} :
    (jumpCall w n d H i saved).value = jump w n d H i saved := by
  cases saved with
  | none => rfl
  | some t =>
    rw [jumpCall, jump]
    split
    · dsimp only
      rw [readPair_value]
    · rfl

theorem jumpCall_work (w : Nat → α) (n d H i : Nat) (saved : Option Target) :
    (jumpCall w n d H i saved).work ≤ 2633*d + 1 := by
  cases saved with
  | none => simp [jumpCall]
  | some t =>
    rw [jumpCall]
    split
    · rename_i hit
      have hd : 0 < d := by omega
      have h := readPair_work w n (bucket d) (H / scale d) t.rank
      rw [bandScale_bucket hd] at h
      have := scale_le hd
      dsimp only
      omega
    · dsimp only
      omega

def pushCall (w : Nat → α) (n d H : Nat) : Timed (Option Pending) :=
  if 1 < d then
    let rank := rankCall w n d H
    ⟨rank.value.map (fun r => ⟨r, (H / scale d) % 4⟩), rank.work + 1⟩
  else ⟨none, 1⟩

theorem pushCall_value : (pushCall w n d H).value = pushPending w n d H := by
  unfold pushCall pushPending record
  split
  · simp only [rankCall_value]
  · rfl

theorem pushCall_work (w : Nat → α) (n d H : Nat) : (pushCall w n d H).work ≤ 2633*d + 1 := by
  unfold pushCall
  split
  · exact Nat.add_le_add_right (rankCall_work w n H (by omega)) _
  · dsimp only
    omega

def installCall (w : Nat → α) (n i d H q : Nat) (src : Option (Nat × Nat)) :
    Timed (Option (Nat × Target)) :=
  match src with
  | none => ⟨none, 1⟩
  | some (a,G) =>
    let J := target G H d
    if q ≤ J ∧ J+a ≤ H+d then
      let rank := rankCall w n a J
      let recd := rank.value.map fun r =>
        (bucket a, (⟨r, J / scale a - q / scale a, (i-G) / quantum a⟩ : Target))
      ⟨recd, rank.work + 1⟩
    else ⟨none, 1⟩

theorem installCall_value {src : Option (Nat × Nat)} :
    (installCall w n i d H q src).value = install w n i d H q src := by
  cases src with
  | none => rfl
  | some pair =>
    obtain ⟨a,G⟩ := pair
    rw [installCall, install, makeTarget]
    dsimp only
    split
    · dsimp only
      rw [rankCall_value]
      cases rankOf w n a (target G H d) <;> rfl
    · rfl

theorem installCall_work (w : Nat → α) (n i d H q : Nat) (s : Slots) :
    (installCall w n i d H q (source w n i d s)).work ≤ 2633*d + 1 := by
  cases hs : source w n i d s with
  | none => simp [installCall]
  | some pair =>
    obtain ⟨a,G⟩ := pair
    obtain ⟨_, _, entry⟩ := pick_some hs
    obtain ⟨_, low, high⟩ := nearEntry_iff.mp entry
    rw [installCall]
    dsimp only
    split
    · have := rankCall_work w n (target G H d) (show 0 < a by omega)
      dsimp only
      omega
    · dsimp only
      omega

/-- The first unchanged cell stops the loop. The running count gives
both the number of levels to rewrite and the work charge. -/
def gridLoop (x y : Nat) : Nat → Nat → Timed Nat
  | 0, k => ⟨k, k+1⟩
  | m+1, k =>
    if x = y then ⟨k, k+1⟩ else gridLoop (x/2) (y/2) m (k+1)

theorem gridLoop_spec (x y m k : Nat) :
    gridLoop x y m k = ⟨k + changes x y m, k + changes x y m + 1⟩ := by
  induction m generalizing x y k with
  | zero => rfl
  | succ m ih =>
    rw [gridLoop, changes]
    split
    · rfl
    · rw [ih, Nat.add_assoc k 1]

/-- The slot loop uses two shifts, even when the scan crosses many grid
levels with a small local period. -/
private def shiftTarget (b i q : Nat) : Option Target → Option Target
  | none => none
  | some t =>
    let shift := (q >>> (b/8)) - (i >>> (b/8))
    if shift ≤ t.delta then some { t with delta := t.delta - shift } else none

private theorem shiftTarget_eq (b i q : Nat) (prev : Option Target) :
    shiftTarget b i q prev = moveTarget b i q prev := by
  cases prev with
  | none => rfl
  | some t =>
    rw [shiftTarget, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    rfl

/-- The bucket of the current event is computed before the slot loop. -/
private def changeAt (i current q : Nat) (s : Slots) (new : Option Pending)
    (fresh : Option (Nat × Target)) (b : Nat) : Slot :=
  let old := s b
  let pend := if current < b then old.pending else if b = current then new else none
  let saved := match fresh with
    | some (c,t) => if b = c then some t else shiftTarget b i q old.saved
    | none => shiftTarget b i q old.saved
  ⟨pend, saved⟩

private theorem changeAt_eq (i d q : Nat) (s : Slots) (new : Option Pending)
    (fresh : Option (Nat × Target)) :
    changeAt i (bucket d) q s new fresh = change i d q s new fresh := by
  funext b
  cases fresh <;> simp only [changeAt, change, updatePending, updateSaved, shiftTarget_eq]

/-- The number of grid levels is supplied by preprocessing. Each of the
`size` iterations of `packLoop` performs one `changeAt` and one `Slot.encode`.
The additive `d` charge covers finding dyadic scales for a fixed number
of queries of weight at most `d`, even by successive shifts. -/
def stepAt (w : Nat → α) (n levels i table d : Nat) : Timed State :=
  let s := readSlot table
  let current := bucket d
  let src := sourceCall w n i d s
  let ext := extensionCall w n i d
  let dist := jumpCall w n d ext.value i (s current).saved
  let q := ext.value + dist.value
  let push := pushCall w n d ext.value
  let fresh := installCall w n i d ext.value q src.value
  let grid := gridLoop i q levels 0
  let size := max (current + 1) (8 * grid.value)
  let updated := changeAt i current q s push.value fresh.value
  let bits := refresh table updated size
  ⟨⟨q, bits⟩, src.work + ext.work + dist.work + push.work + fresh.work + grid.work + size + d⟩

def stepCall (w : Nat → α) (n p i table d : Nat) :=
  stepAt w n (p.log2+1) i table d

theorem stepCall_value : (stepCall w n p i table d).value = step w n p i table d := by
  simp only [stepCall, stepAt, changeAt_eq, step, sourceCall_value, extensionCall_value, jumpCall_value,
    pushCall_value, installCall_value, gridLoop_spec, Nat.zero_add, advance, updateSize]

/-- Include the local-period query in the charge for a nonterminal step.
No invariant about the historical contents of the table is needed here.
A decoded source must pass the near-doubling test, so the additional
candidate search necessarily costs at most a constant times `d`. -/
theorem stepCall_work (hp : Least (Period w n) p) (hi : i ≤ n) (hd : mu w n i = d) :
    let q := (step w n p i table d).cut
    (localPeriod w n p i).work + (stepCall w n p i table d).work + 1 ≤
      3000 * stepUnits d (q-i) (changes i q (p.log2+1)) := by
  let s := readSlot table
  let H := extend w n i d
  let q := H + jump w n d H i (s (bucket d)).saved
  have jp := jump_pos w n d H i (s (bucket d)).saved
  have ext := extensionCall_work (w := w) (n := n) (i := i) (d := d) (q := q) (by
    change H < q
    omega)
  have src := sourceCall_work w n i d s
  have dist := jumpCall_work w n d H i (s (bucket d)).saved
  have push := pushCall_work w n d H
  have fresh := installCall_work w n i d H q s
  have lp := localPeriod_work hp hi
  rw [hd] at lp
  simp only [stepCall, stepAt, sourceCall_value, extensionCall_value, jumpCall_value, gridLoop_spec,
    Nat.zero_add]
  change (localPeriod w n p i).work +
      ((sourceCall w n i d s).work + (extensionCall w n i d).work +
        (jumpCall w n d H i (s (bucket d)).saved).work + (pushCall w n d H).work +
        (installCall w n i d H q (source w n i d s)).work +
        (changes i q (p.log2+1) + 1) + max (bucket d + 1) (8 * changes i q (p.log2+1)) + d) +
      1 ≤ 3000 * stepUnits d (q-i) (changes i q (p.log2+1))
  unfold stepUnits
  omega

end Leftmost.TimedScan

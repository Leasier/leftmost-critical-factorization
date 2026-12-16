import QuerySpace

/-!
# Increasing distance reports for the two-stream lemma (Appendix A)

`twoStream` builds two short-window summaries. Scan distances once, querying
both summaries at the corresponding indices. A tick of this scan includes a
constant-time report. Any additional work or storage of the caller's consumer
is separate. The ordered list occurs only in the specification.
-/

namespace Leftmost.PrimitiveOps

open Window TimedScan

universe u v
variable {α : Type u} {β : Type v} {w : Nat → α} {e b L H n : Nat}

private def distanceLoop (hit : Nat → Bool) (emit : β → Nat → β) :
    Nat → Nat → β → Nat → Timed β
  | 0, _, acc, cost => ⟨acc, cost⟩
  | f + 1, i, acc, cost =>
    let next := if hit i then emit acc i else acc
    distanceLoop hit emit f (i + 1) next (cost + 1)

private theorem distanceLoop_spec (hit : Nat → Bool) (i f : Nat) :
    ∃ xs : List Nat, xs.Pairwise (· < ·) ∧
      (∀ d, d ∈ xs ↔ i ≤ d ∧ d < i + f ∧ hit d = true) ∧ xs.length ≤ f ∧
      ∀ (β : Type v) (emit : β → Nat → β) (init : β) (cost : Nat),
        distanceLoop hit emit f i init cost = ⟨xs.foldl emit init, cost + f⟩ := by
  induction f generalizing i with
  | zero =>
    refine ⟨[], .nil, ?_, Nat.le_refl _, fun _ _ _ _ => rfl⟩
    intro d
    simp
    omega
  | succ f ih =>
    obtain ⟨xs, ordered, reports, len, result⟩ := ih (i + 1)
    refine ⟨if hit i then i :: xs else xs, ?_, ?_, ?_, ?_⟩
    · split
      · exact List.pairwise_cons.mpr ⟨fun j mem => ((reports j).mp mem).1, ordered⟩
      · exact ordered
    · intro d
      by_cases eq : d = i
      · subst d
        split <;> simp [*]
      have lower : i + 1 ≤ d ↔ i ≤ d := by omega
      have upper : i + 1 + f = i + (f + 1) := by omega
      split <;> simp [eq, reports, lower, upper]
    · split
      · exact Nat.succ_le_succ len
      · omega
    · intro β emit init cost
      rw [distanceLoop, result, show cost + 1 + f = cost + (f + 1) by omega]
      split <;> rfl

def DistanceStream (w : Nat → α) (e b L H : Nat) (xs : List Nat) : Prop :=
  xs.Pairwise (· < ·) ∧ ∀ d, d ∈ xs ↔ L ≤ d ∧ d ≤ H ∧ Same w (e - d) b d

variable [DecidableEq α]

/-- Enumerate the distances in increasing order, using the given consumer. -/
def twoStreamFold (w : Nat → α) (e b L H : Nat) (emit : β → Nat → β) (init : β) :
    Timed β :=
  let s := twoStream w e b L H
  distanceLoop s.value emit (H + 1 - L) L init s.work

/-- All consumers see exactly the same strictly increasing reports. -/
theorem twoStreamFold_spec (w : Nat → α) (b : Nat) (he : H ≤ e) (h2 : H < 2 * L) :
    ∃ xs : List Nat, DistanceStream w e b L H xs ∧ xs.length ≤ H + 1 - L ∧
      ∀ (β : Type v) (emit : β → Nat → β) (init : β),
        twoStreamFold w e b L H emit init =
          ⟨xs.foldl emit init, (twoStream w e b L H).work + (H + 1 - L)⟩ := by
  obtain ⟨xs, ordered, reports, len, result⟩ :=
    distanceLoop_spec.{v} (twoStream w e b L H).value L (H + 1 - L)
  refine ⟨xs, ⟨ordered, ?_⟩, len, fun _ _ _ => result _ _ _ _⟩
  intro d
  rw [reports]
  constructor
  · rintro ⟨lo, hi, matchHit⟩
    exact ⟨lo, by omega, (twoStream_spec he h2 lo (by omega)).mp matchHit⟩
  · rintro ⟨lo, hi, same⟩
    exact ⟨lo, by omega, (twoStream_spec he h2 lo hi).mpr same⟩

theorem twoStreamFold_work (w : Nat → α) (b : Nat) (he : H ≤ e) (h2 : H < 2 * L)
    (emit : β → Nat → β) (init : β) :
    (twoStreamFold w e b L H emit init).work ≤ 10 * L := by
  obtain ⟨_, _, _, result⟩ := twoStreamFold_spec.{u,v} w b he h2
  rw [result]
  dsimp only
  have := twoStream_work w e b h2
  omega

/-- Registers of the tail loop, including both summary lookup indices.
The caller may supply a separate bound on the consumer through `safe`. -/
def DistanceFrames (n e b L H : Nat) (hit : Nat → Bool) (emit : β → Nat → β)
    (safe : β → Prop) : Nat → Nat → β → Nat → Timed β → Prop
  | 0, i, acc, cost, out =>
    i = H + 1 ∧ Fits n 2 i ∧ Fits n 5 cost ∧ safe acc ∧ out = ⟨acc, cost⟩
  | f + 1, i, acc, cost, out =>
    L ≤ i ∧ i ≤ H ∧ Fits n 1 i ∧ Fits n 1 (f + 1) ∧ Fits n 1 (e - i) ∧
    Fits n 1 (b + (i - L)) ∧ Fits n 5 cost ∧ safe acc ∧
    DistanceFrames n e b L H hit emit safe f (i + 1)
      (if hit i then emit acc i else acc) (cost + 1) out

private theorem distanceLoop_space (hit : Nat → Bool) (emit : β → Nat → β)
    (safe : β → Prop) (step : ∀ acc d, safe acc → L ≤ d → d ≤ H →
      hit d = true → safe (emit acc d))
    (hp : 0 < L) (he : H ≤ e) (hen : e ≤ n) (hb : b + H ≤ n)
    {i f cost : Nat} {acc : β} (lo : L ≤ i) (stop : i + f = H + 1)
    (hn : 0 < n) (budget : cost + f ≤ 10 * n) (valid : safe acc) :
    DistanceFrames n e b L H hit emit safe f i acc cost
      (distanceLoop hit emit f i acc cost) := by
  induction f generalizing i acc cost with
  | zero =>
    exact ⟨stop, scaled_fits (k := 1) (by omega), scaled_fits (k := 4) (by omega),
      valid, rfl⟩
  | succ f ih =>
    rw [DistanceFrames, distanceLoop]
    refine ⟨lo, by omega, index_fits (by omega), index_fits (by omega),
      index_fits (by omega), index_fits (by omega), scaled_fits (k := 4) (by omega),
      valid, ih (by omega) (by omega) (by omega) ?_⟩
    split
    · rename_i matched
      exact step acc i valid lo (by omega) matched
    · exact valid

/-- The bounds cover the parameters, both matching summaries and calls,
the concrete matcher's registers and reads, and the enumeration loop.
Use `safe := fun _ => True` to exclude caller state. -/
theorem twoStreamFold_space (w : Nat → α) (hl : L ≤ H) (h2 : H < 2 * L)
    (he : H ≤ e) (hen : e ≤ n) (hb : b + H ≤ n)
    (emit : β → Nat → β) (init : β) :
    Fits n 1 e ∧ Fits n 1 b ∧ Fits n 1 L ∧ Fits n 1 H ∧
    PiecesFit w n e b L H ∧ MatchingFits w n ∧
    ∀ safe : β → Prop, safe init →
      (∀ acc d, safe acc → L ≤ d → d ≤ H → Same w (e - d) b d → safe (emit acc d)) →
      DistanceFrames n e b L H (twoStream w e b L H).value emit safe
        (H + 1 - L) L init (twoStream w e b L H).work (twoStreamFold w e b L H emit init) := by
  have hn : 0 < n := by omega
  refine ⟨index_fits hen, index_fits (by omega), index_fits (by omega), index_fits (by omega),
    pieces_fit w hn (by omega) he hen hb h2, matching_space w hn, ?_⟩
  intro safe start step
  have := twoStream_work w e b h2
  refine distanceLoop_space _ _ _ ?_ (by omega) he hen hb (Nat.le_refl _)
    (by omega) hn (by omega) start
  intro acc d valid lo hi hit
  exact step acc d valid lo hi ((twoStream_spec he h2 lo hi).mp hit)

/-- The order-sensitive decimal accumulator records reports 5 then 7.
The other runs cover an empty output and a singleton range. -/
theorem twoStreamFold_example :
    (twoStreamFold (fun i => i % 2) 7 8 4 7 (fun a d => 10 * a + d) 0).value = 57 ∧
    (twoStreamFold (fun i => i) 7 8 4 7 (fun a d => 10 * a + d) 8).value = 8 ∧
    (twoStreamFold (fun _ => 0) 3 3 3 3 (fun a d => 10 * a + d) 0).value = 3 := by
  decide

end Leftmost.PrimitiveOps

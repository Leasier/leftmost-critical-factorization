import GSParse
import MatchStream

/-!
# A resumable equality-only exact matcher

`parse` prepares two period parameters and a cut. `advance` examines one
alignment, reports whether it is a hit, and gives the next cursor. No
table, occurrence list, substring, or alphabet order is used. `stream`
consumes the reports with a supplied update function. The specific
backend `matcher` just maintains the three-start summary of `Matching`.
-/

namespace Leftmost.GS

open Window PrimitiveOps

universe u
variable {α : Type u} {w : Nat → α} {a b x n m i d e r q : Nat}

universe v
variable {β : Type v} {p h lo hi u : Nat} {v : Split}

/-- Position of the current alignment and the number of symbols already
matched in its search suffix. -/
structure Cursor where
  start : Nat
  kept : Nat
  deriving Repr, DecidableEq

structure Output where
  next : Cursor
  hit : Bool
  deriving Repr, DecidableEq

variable {cur : Cursor}

structure Aligned (w : Nat → α) (p h : Nat) (v : Split) (cur : Cursor) : Prop where
  len : cur.kept ≤ h-v.cut
  copy : Same w (p+v.cut) (cur.start+v.cut) cur.kept

/-- Relate the expense of the omitted prefix to the shift after a
complete suffix match. -/
theorem Prepared.prefix_bound (ok : Prepared w p h v) :
    v.cut ≤ 4*(move v.scope (h-v.cut)).step := by
  unfold move
  split
  · rename_i inside
    change v.cut ≤ 4*v.scope.root
    have := ok.small inside.1
    omega
  · change v.cut ≤ 4*((h-v.cut)/4+1)
    have := ok.short
    omega

private theorem split_match (fits : u ≤ h) :
    Same w p x h ↔ Same w p x u ∧ Same w (p+u) (x+u) (h-u) := by
  constructor
  · intro copy
    refine ⟨fun i hi => copy i (by omega), ?_⟩
    intro i hi
    rw [Nat.add_assoc, Nat.add_assoc]
    exact copy _ (by omega)
  · rintro ⟨left, right⟩ i hi
    by_cases before : i < u
    · exact left i before
    have eq := right (i-u) (by omega)
    rwa [show p+u+(i-u) = p+i by omega, show x+u+(i-u) = x+i by omega] at eq

section Execute

variable [DecidableEq α]

/-- Test the omitted prefix only after matching the search suffix. -/
def complete (w : Nat → α) (p h x : Nat) (v : Split) (q : Nat) : Timed Bool :=
  if q = h-v.cut then
    let u := common w p x v.cut 0
    ⟨decide (u.value = v.cut), u.work⟩
  else ⟨false, 0⟩

def advance (w : Nat → α) (p h : Nat) (v : Split) (cur : Cursor) : Timed Output :=
  let l := common w (p+v.cut) (cur.start+v.cut) (h-v.cut) cur.kept
  let u := complete w p h cur.start v l.value
  let t := move v.scope l.value
  ⟨⟨⟨cur.start+t.step, t.keep⟩, u.value⟩, l.work+u.work+1⟩

private theorem complete_spec (ok : Prepared w p h v) {l : Timed Nat}
    (c : Common w (p+v.cut) (x+v.cut) (h-v.cut) m 0 l) :
    let out := complete w p h x v l.value
    (out.value = true ↔ Same w p x h) ∧ out.work ≤ 4*(move v.scope l.value).step+1 := by
  rw [split_match ok.fits]
  simp only [complete]
  split
  · rename_i full
    have test := common_spec (w := w) (a := p) (b := x) (m := 0) (n := v.cut)
      (fun i hi => False.elim (Nat.not_lt_zero i hi)) (Nat.zero_le _)
    rw [full]
    simp only [decide_eq_true_eq]
    constructor
    · constructor
      · intro hit
        exact ⟨hit ▸ test.copy, full ▸ c.copy⟩
      · rintro ⟨left, _⟩
        exact Nat.le_antisymm test.upper (test.best _ (Nat.le_refl _) left)
    · have := test.ticks
      have := test.upper
      have := ok.prefix_bound
      omega
  · rename_i failed
    refine ⟨⟨fun bad => by contradiction, ?_⟩, Nat.zero_le _⟩
    rintro ⟨_, right⟩
    exact False.elim (failed (Nat.le_antisymm c.upper (c.best _ (Nat.le_refl _) right)))

end Execute

/-- Every nonterminal alignment advances, preserves a certified prefix,
and reports an exact match. No strictly intermediate start is possible.
The cost inequality counts both comparison loops and one alignment tick. -/
structure Progress (w : Nat → α) (p h : Nat) (v : Split) (cur : Cursor)
    (out : Timed Output) : Prop where
  forward : cur.start < out.value.next.start
  range : out.value.next.start + out.value.next.kept ≤ cur.start + h + 1
  valid : Aligned w p h v out.value.next
  reports : out.value.hit = true ↔ Same w p cur.start h
  skips : ∀ i, cur.start < i → Same w p i h → out.value.next.start ≤ i
  ticks : out.work + cur.kept ≤ 11*(out.value.next.start-cur.start) + out.value.next.kept

theorem advance_spec [DecidableEq α] (ok : Prepared w p h v) (state : Aligned w p h v cur) :
    Progress w p h v cur (advance w p h v cur) := by
  let l := common w (p+v.cut) (cur.start+v.cut) (h-v.cut) cur.kept
  let t := move v.scope l.value
  let u := complete w p h cur.start v l.value
  have c : Common w (p+v.cut) (cur.start+v.cut) (h-v.cut) cur.kept 0 l :=
    common_spec state.copy state.len
  have endBound := c.upper
  have shift : Safe w (p+v.cut) l.value t := safe ok.active ok.clear c.upper (by omega)
  have pos := shift.pos
  have size := shift.size
  have report : (u.value = true ↔ Same w p cur.start h) ∧ u.work ≤ 4*t.step+1 :=
    complete_spec ok c
  change Progress _ _ _ _ _ ⟨⟨⟨cur.start+t.step, t.keep⟩, u.value⟩, l.work+u.work+1⟩
  refine ⟨show cur.start < cur.start+t.step by omega, ?_, ?_, report.1, ?_, ?_⟩
  · change cur.start+t.step+t.keep ≤ cur.start+h+1
    omega
  · refine ⟨show t.keep ≤ h-v.cut by omega, ?_⟩
    change Same w (p+v.cut) (cur.start+t.step+v.cut) t.keep
    rw [show cur.start+t.step+v.cut = cur.start+v.cut+t.step by omega]
    exact shift.reuse _ c.copy
  · intro i later copy
    have suffix := ((split_match ok.fits).mp copy).2
    have sub : Same w (p+v.cut) (i+v.cut) l.value := fun j hj => suffix j (by omega)
    have per := Band.of_overlap c.copy sub (by omega)
    have := shift.least _ (by omega) per
    change cur.start+t.step ≤ i
    omega
  · change l.work+u.work+1+cur.kept ≤ 11*(cur.start+t.step-cur.start)+t.keep
    have := c.ticks
    have := shift.work
    have := report.2
    omega

variable {out : Timed Output} {xs : List Nat}

private theorem Progress.prepend (pr : Progress w p h v cur out) (inside : cur.start < hi)
    (tail : SortedStream w p h out.value.next.start hi xs) :
    SortedStream w p h cur.start hi (if out.value.hit then cur.start::xs else xs) := by
  have forward := pr.forward
  have later (i : Nat) (mem : i ∈ xs) : cur.start < i :=
    Nat.lt_of_lt_of_le forward ((tail.2 i).mp mem).1
  have old (i : Nat) (mem : i ∈ xs) : Hit w p h cur.start hi i :=
    ⟨Nat.le_of_lt (later i mem), ((tail.2 i).mp mem).2⟩
  have new (i : Nat) (hit : Hit w p h cur.start hi i) (lt : cur.start < i) : i ∈ xs :=
    (tail.2 i).mpr ⟨pr.skips i lt hit.2.2, hit.2⟩
  split
  · rename_i yes
    refine ⟨List.pairwise_cons.mpr ⟨later, tail.1⟩, ?_⟩
    intro i
    rw [List.mem_cons]
    constructor
    · rintro (rfl | mem)
      · exact ⟨Nat.le_refl _, inside, pr.reports.mp yes⟩
      · exact old i mem
    · intro hit
      have := hit.1
      by_cases eq : i = cur.start
      · exact .inl eq
      · exact .inr (new i hit (by omega))
  · rename_i no
    refine ⟨tail.1, ?_⟩
    intro i
    refine ⟨old i, ?_⟩
    intro hit
    have := hit.1
    by_cases eq : i = cur.start
    · subst i
      exact False.elim (no (pr.reports.mpr hit.2.2))
    exact new i hit (by omega)

variable [DecidableEq α]

/-- A tail loop with arbitrary report consumer. Only the supplied
consumer determines the representation of accumulated output. -/
def streamLoop (w : Nat → α) (p h hi : Nat) (v : Split)
    (emit : β → Nat → β) (cur : Cursor) (acc : β) (cost fuel : Nat) : Timed β :=
  match fuel with
  | 0 => ⟨acc, cost+1⟩
  | k+1 =>
    if cur.start < hi then
      let out := advance w p h v cur
      let next := if out.value.hit then emit acc cur.start else acc
      streamLoop w p h hi v emit out.value.next next (cost+out.work) k
    else ⟨acc, cost+1⟩

def stream (w : Nat → α) (p h lo hi : Nat) (emit : β → Nat → β) (init : β) : Timed β :=
  let b := parse w p h
  streamLoop w p h hi b.value emit ⟨lo, 0⟩ init b.work (hi-lo)

variable {top fuel cost : Nat}

private theorem streamLoop_spec (ok : Prepared w p h v) (emit : β → Nat → β)
    (acc : β) (state : Aligned w p h v cur) (bound : hi ≤ top)
    (upper : cur.start+cur.kept ≤ top+h) (enough : hi ≤ cur.start+fuel) :
    let out := streamLoop w p h hi v emit cur acc cost fuel
    (∃ xs, SortedStream w p h cur.start hi xs ∧ out.value = xs.foldl emit acc) ∧
    out.work + 11*cur.start + cur.kept ≤ cost + 11*(top+h) + 1 := by
  induction fuel generalizing cur acc cost with
  | zero =>
    simp only [streamLoop]
    refine ⟨⟨[], ⟨List.Pairwise.nil, ?_⟩, rfl⟩, by omega⟩
    intro i
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨_, _, _⟩
    omega
  | succ k ih =>
    simp only [streamLoop]
    split
    · rename_i inside
      have pr := advance_spec ok state
      generalize advance w p h v cur = out at *
      have fwd := pr.forward
      have range := pr.range
      obtain ⟨⟨xs, st, val⟩, work⟩ :=
        ih (cost := cost+out.work) (if out.value.hit then emit acc cur.start else acc)
          pr.valid (by omega) (by omega)
      refine ⟨⟨_, pr.prepend inside st, ?_⟩, ?_⟩
      · rw [val]
        split <;> rfl
      · have := pr.ticks
        omega
    · rename_i outside
      refine ⟨⟨[], ⟨List.Pairwise.nil, ?_⟩, rfl⟩, ?_⟩
      · intro i
        simp only [List.not_mem_nil, false_iff]
        rintro ⟨_, _, _⟩
        omega
      change cost+1+11*cur.start+cur.kept ≤ cost+11*(top+h)+1
      omega

/-- The list is an existential witness in the specification. Work counts
all alignment, preprocessing and comparison iterations including setup
and termination. Each emitted hit also takes one consumer update. -/
theorem stream_spec (w : Nat → α) (p h lo hi : Nat) (emit : β → Nat → β) (init : β) :
    let out := stream w p h lo hi emit init
    (∃ xs, SortedStream w p h lo hi xs ∧ out.value = xs.foldl emit init) ∧
    out.work ≤ 25*matchWork h lo hi := by
  obtain ⟨ok, fee⟩ := parse_spec w p h
  have start : Aligned w p h (parse w p h).value ⟨lo, 0⟩ :=
    ⟨Nat.zero_le _, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  have run := streamLoop_spec (cost := (parse w p h).work) (hi := hi)
    (top := max lo hi) (fuel := hi-lo) ok emit init start (by omega)
    (show lo+0 ≤ max lo hi+h by omega) (show hi ≤ lo+(hi-lo) by omega)
  refine ⟨run.1, ?_⟩
  have bound := run.2
  simp only [stream, matchWork] at *
  omega

/-- The fixed-size summary consumer gives a backend of the exact type
used by the paper's period, repeat, local and candidate procedures. -/
def matcher (w : Nat → α) : Matcher w where
  run p h lo hi := (stream w p h lo hi pushHit .empty).value
  valid p h lo hi := by
    obtain ⟨xs, st, val⟩ := (stream_spec w p h lo hi pushHit .empty).1
    rw [val]
    exact st.valid

theorem probe_refinement (w : Nat → α) (p h lo hi : Nat) :
    let out := stream w p h lo hi pushHit .empty
    out.value = ((reference w).call p h lo hi).value ∧ out.work ≤ 25*matchWork h lo hi := by
  rw [Matcher.unique (reference w) (matcher w)]
  exact ⟨rfl, (stream_spec w p h lo hi pushHit .empty).2⟩

end Leftmost.GS

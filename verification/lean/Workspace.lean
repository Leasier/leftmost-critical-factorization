import Scratch
import Solve
import Transition
import MatchBounds
import MatchStream

/-!
# Live data at each iteration of the costed scan

The bounds here track scan and refresh accumulators throughout execution,
including the optional source, new records, and all intermediate packed
values. The matching summaries, anchor offsets and candidate lists have
separate uniform bounds in `Scratch`. These statements describe logical
data in a tail-recursive word-RAM evaluation. `GSBounds` separately tracks
the internal frames of the matching stream.
-/

namespace Leftmost.TimedScan

open PrimitiveOps Amortized

universe u
variable {α : Type u} {w : Nat → α}
variable {n p r fuel D H q k acc : Nat} {st : State} {weights next N : Nat → Nat}

/-- An exact backend may discard all but three indices after any request
whose pattern and text are in bounds. -/
theorem matcher_fits {h lo hi : Nat} (m : Matcher w) (ok : RequestFits n p h lo hi) :
    SummaryFits n (m.call p h lo hi).value :=
  summary_fits (m.valid ..) ok.high

/-- The three-index bound also holds after each prefix of a sorted stream. -/
theorem pause_fits {h lo hi : Nat} {xs ys : List Nat} (ok : RequestFits n p h lo hi)
    (st : SortedStream w p h lo hi (xs ++ ys)) :
    SummaryFits n (xs.foldl pushHit .empty) := by
  obtain ⟨_, hstop, valid⟩ := st.pause
  exact summary_fits valid (Nat.le_trans hstop ok.high)

/-- Both matching summaries of a two-piece query can be retained at once
in six index words and two tags. -/
theorem two_stream_fits {e b L : Nat} (m : Matcher w) (ok : StreamsFit n e b L H) :
    SummaryFits n (m.call b L (e-H) (e-L+1)).value ∧
    SummaryFits n (m.call (e-L) L b (b+(H-L)+1)).value :=
  ⟨matcher_fits m ok.1, matcher_fits m ok.2⟩

variable [DecidableEq α]

/-- The bucket count and every bit offset can be represented in four and
nine words respectively, including on very short inputs. -/
theorem offset_fits (hp : 0 < p) (hpn : p ≤ n) (hk : k ≤ capacity p) :
    Fits n 4 k ∧ Fits n 9 (30*k) := by
  have h := (Nat.log2_lt (by omega : p ≠ 0)).mpr (Nat.lt_pow_self (a := 2) (n := p) (by decide))
  unfold capacity at hk
  exact ⟨scaled_fits (k := 3) (by omega), scaled_fits (k := 8) (by omega)⟩

/-- The data produced by one actual nonterminal iteration. The raw target
coordinate is bounded even if its rank lookup will fail. -/
def StepFits (w : Nat → α) (n p : Nat) (st : State) (D : Nat) : Prop :=
  let s := readSlot st.table
  let src := (sourceCall w n st.cut D s).value
  let H := (extensionCall w n st.cut D).value
  let dist := (jumpCall w n D H st.cut (s (bucket D)).saved).value
  let q := H + dist
  let new := (pushCall w n D H).value
  let fresh := (installCall w n st.cut D H q src).value
  let grid := (gridLoop st.cut q (p.log2+1) 0).value
  let k := max (bucket D + 1) (8 * grid)
  Fits n 1 D ∧ Fits n 1 H ∧ Fits n 1 dist ∧ Fits n 1 q ∧
  (∀ a G, src = some (a,G) → Fits n 1 a ∧ Fits n 1 G ∧ Fits n 1 (target G H D)) ∧
  (∀ recd, new = some recd → recd.Valid) ∧
  (∀ b t, fresh = some (b,t) → Fits n 4 b ∧ t.Valid) ∧
  Fits n 1 grid ∧ Fits n 4 k ∧ Fits n 9 (30*k) ∧
  PackFits n (change st.cut D q s new fresh) k (st.table >>> (30*k))

private theorem source_fits (ok : Records w n st.cut (readSlot st.table))
    (adv : Advance w n st.cut D H q) {a G : Nat}
    (src : source w n st.cut D (readSlot st.table) = some (a,G)) :
    Fits n 1 a ∧ Fits n 1 G ∧ Fits n 1 (target G H D) := by
  obtain ⟨_, _, prior, sep, _⟩ := ok.pending.source_sound adv.least src
  have gi := prior.hn
  have start := adv.start
  have stop := adv.stop
  have := (target_spec (by omega : G ≤ H) adv.least.1.1).2.1
  exact ⟨index_fits (by omega), index_fits (by omega), index_fits (by omega)⟩

private theorem fresh_fits (pr : Problem w n p r) (inv : Invariant w n p r st)
    (adv : Advance w n st.cut D H q) (dp : D ≤ p) {b : Nat} {t : Target}
    (fresh : install w n st.cut D H q (source w n st.cut D (readSlot st.table)) = some (b,t)) :
    Fits n 4 b ∧ t.Valid := by
  have sound := (inv.records.update adv).sound b
  have stored : (updated w n st.cut D H q (readSlot st.table) b).saved = some t := by
    simp [updated, change, updateSaved, fresh]
  refine ⟨?_, sound.valid t stored⟩
  unfold install at fresh
  split at fresh
  · contradiction
  · rename_i a G src
    obtain ⟨_, _, prior, sep, _⟩ := inv.records.pending.source_sound adv.least src
    obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp fresh
    have he := (Prod.mk.inj eq).1
    have limit := bucket_lt_capacity prior.least.1.1 (show a ≤ p by omega)
    exact (offset_fits pr.period.1.1 pr.period.1.2.1 (by omega : b ≤ capacity p)).1

theorem step_fits (pr : Problem w n p r) (inv : Invariant w n p r st)
    (ir : st.cut < r) (hd : Least (Local w n st.cut) D) : StepFits w n p st D := by
  let H := extend w n st.cut D
  let s := readSlot st.table
  let dist := jump w n D H st.cut (s (bucket D)).saved
  let q := H + dist
  let grid := changes st.cut q (p.log2+1)
  let k := updateSize p st.cut D q
  have dp := Nat.le_of_lt (pr.before inv.start ir hd).1
  have adv : Advance w n st.cut D H q := pr.advance inv.start ir inv.records hd rfl rfl
  have next : q ≤ r := adv.not_past (Nat.le_of_lt ir) (by
    rw [pr.answer]
    exact (pr.before inv.start ir hd).1)
  have pos := pr.period.1.1
  have pn := pr.period.1.2.1
  have rp := pr.range.2.1
  have stop : H + dist ≤ n := Nat.le_trans next (Nat.le_trans (Nat.le_of_lt rp) pn)
  have valid := inv.records.update adv
  have gridLength : grid ≤ p.log2+1 := changes_le_scales ..
  have count : k ≤ capacity p := by
    have := bucket_lt_capacity hd.1.1 dp
    change max (bucket D+1) (8*grid) ≤ capacity p
    unfold capacity at *
    omega
  have levels := (Nat.log2_lt (by omega : p ≠ 0)).mpr (Nat.lt_pow_self (a := 2) (n := p) (by decide))
  have offsets := offset_fits pos pn count
  simp only [StepFits, sourceCall_value, extensionCall_value, jumpCall_value, pushCall_value,
    installCall_value, gridLoop_spec, Nat.zero_add]
  refine ⟨index_fits (by omega), index_fits (show H ≤ n by omega),
    index_fits (show dist ≤ n by omega), index_fits stop,
    fun _ _ => source_fits inv.records adv, ?_, fun _ _ => fresh_fits pr inv adv dp,
    index_fits (show grid ≤ n by omega), offsets.1, offsets.2,
    refresh_fits pos pn (fun b _ => valid.valid b) count inv.space⟩
  intro recd entry
  unfold pushPending at entry
  split at entry
  · exact record_valid entry
  · contradiction

/-- Registers preserved across iterations. The work counter is useful for
the formal cost model and can be dropped when only the answer is wanted. -/
def FrameFits (n fuel : Nat) (st : State) (acc : Nat) : Prop :=
  Fits n 1 fuel ∧ Fits n 1 st.cut ∧ Fits n 240 st.table ∧ Fits n 24 acc

/-- Inspect exactly the successive frames of `loopCall`. Exhaustion of fuel
does not certify a run. The tail call reuses the same registers. -/
def ScanFits (w : Nat → α) (n p : Nat) : Nat → State → Nat → Prop
  | 0, _, _ => False
  | fuel+1, st, acc =>
    let d := localPeriod w n p st.cut
    FrameFits n (fuel+1) st acc ∧
    if d.value = p then Fits n 1 d.value ∧ Fits n 24 (acc+d.work+1)
    else
      let t := stepCall w n p st.cut st.table d.value
      StepFits w n p st d.value ∧ ScanFits w n p fuel t.value (acc+d.work+t.work+1)

private theorem loopCall_ge (w : Nat → α) (n p fuel : Nat) (st : State) (acc : Nat) :
    acc ≤ (loopCall w n p fuel st acc).work := by
  induction fuel generalizing st acc with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    rw [loopCall_succ]
    dsimp only
    split
    · dsimp only
      omega
    · exact Nat.le_trans (by omega) (ih _ _)

theorem scan_fits (pr : Problem w n p r) (inv : Invariant w n p r st)
    (follows : Follows w n p weights next r fuel st) (hf : fuel ≤ n)
    (budget : Fits n 24 (loopCall w n p fuel st acc).work) :
    ScanFits w n p fuel st acc := by
  have hp := pr.period.1.1
  have pn := pr.period.1.2.1
  have rn := pr.first.1.1
  have frame (s : State) (fuel cost : Nat) (state : Invariant w n p r s)
      (len : fuel ≤ n) (allowed : Fits n 24 (loopCall w n p fuel s cost).work) :
      FrameFits n fuel s cost :=
    ⟨index_fits len, index_fits (Nat.le_trans state.bound rn), table_fits hp pn state.space,
      Nat.lt_of_le_of_lt (loopCall_ge ..) allowed⟩
  induction follows generalizing acc with
  | @stop fuel st _ equal =>
    have current := frame _ _ _ inv hf budget
    have localEq := localPeriod_eq pr.period (Nat.le_trans inv.bound rn)
    rw [ScanFits]
    simp only [localEq, equal, ↓reduceIte]
    rw [loopCall_succ] at budget
    simp only [localEq, equal, ↓reduceIte] at budget
    exact ⟨current, index_fits pn, budget⟩
  | @move fuel st before diff _ _ _ _ ih =>
    have current := frame _ _ _ inv hf budget
    have localEq := localPeriod_eq pr.period (Nat.le_trans inv.bound rn)
    have hd := mu_spec w pr.positive st.cut
    have nextInv := (step_correct pr inv before hd).2.1
    rw [ScanFits]
    simp only [localEq, diff, ↓reduceIte, stepCall_value]
    rw [loopCall_succ] at budget
    simp only [localEq, diff, ↓reduceIte, stepCall_value] at budget
    exact ⟨current, step_fits pr inv before hd, ih nextInv (by omega) budget⟩

/-- The costed evaluator's period, initial cut, and entire scan, including
the work accumulator both before and after the last local-period query. -/
def SolveFits (w : Nat → α) (n : Nat) : Prop :=
  let gp := period w n
  let start := startCall w n gp.value
  Fits n 1 gp.value ∧ Fits n 1 (gp.value.log2+1) ∧
    ScanFits w n gp.value n start.value (gp.work + start.work + gp.value)

theorem solve_space (pr : Problem w n p r)
    (follows : Follows w n p weights next r n (initial w n p))
    (tr : Trace weights N r) (mv : Moves next r) (bound : ∀ i, i < r → weights i ≤ p) :
    SolveFits w n := by
  have work := solve_work pr.period (Nat.le_of_lt pr.range.2.1) follows tr mv bound
  have budget : Fits n 24 (solve w n).work := scaled_fits (k := 23) (by omega)
  have eq := (period_spec w pr.positive).unique pr.period
  simp only [SolveFits, solve, eq, startCall_value pr.period] at budget ⊢
  have pn := pr.period.1.2.1
  have pos := pr.period.1.1
  have levels := (Nat.log2_lt (by omega : p ≠ 0)).mpr (Nat.lt_pow_self (a := 2) (n := p) (by decide))
  exact ⟨index_fits pn, index_fits (by omega),
    scan_fits pr (initial_valid pr) follows (Nat.le_refl _) budget⟩

end Leftmost.TimedScan

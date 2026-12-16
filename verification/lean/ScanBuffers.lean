import Execution
import CandidateSpace
import PrimitiveSpace

/-!
# Intermediate data of a costed scan

The recursion predicates below follow exactly the executed branches, and
relate the last frame to the returned data. They account for extension,
grid updates, and the search for a source. The cell bounds cover all four
ways a candidate window is requested: pending reconstruction, target
lookup, insertion of a pending endpoint, and installation of a target.
-/

namespace Leftmost.TimedScan

open PrimitiveOps Amortized

universe u
variable {α : Type u} [DecidableEq α] {w : Nat → α}
variable {n p r i d H q b cell rank fuel acc : Nat}

/-! ## Extension and grid registers -/

def ExtensionFrames (w : Nat → α) (n d : Nat) : Nat → Nat → Nat → Timed Nat → Prop
  | 0, i, acc, out => Fits n 1 i ∧ Fits n 1 acc ∧ out = ⟨i, acc⟩
  | fuel+1, i, acc, out =>
    Fits n 1 (fuel+1) ∧ Fits n 1 i ∧ Fits n 1 acc ∧
    i < n ∧ i+d < n ∧ Fits n 1 (acc+1) ∧
    if w i ≠ w (i+d) then out = ⟨i, acc+1⟩
    else ExtensionFrames w n d fuel (i+1) (acc+1) out

private theorem extension_frames (w : Nat → α) (room : i+fuel+d ≤ n) (cost : acc ≤ i) :
    ExtensionFrames w n d fuel i acc (extendLoop w d fuel i acc) := by
  induction fuel generalizing i acc with
  | zero => exact ⟨index_fits (by omega), index_fits (by omega), rfl⟩
  | succ f ih =>
    rw [ExtensionFrames, extendLoop]
    refine ⟨index_fits (by omega), index_fits (by omega), index_fits (by omega),
      by omega, by omega, index_fits (by omega), ?_⟩
    split
    · rfl
    · exact ih (by omega) (by omega)

theorem extension_space (w : Nat → α) (hd : 0 < d) (room : i+d ≤ n) :
    ExtensionFrames w n d (n-d-i) i 0 (extensionCall w n i d) ∧
    Fits n 1 (extensionCall w n i d).value ∧ Fits n 1 (extensionCall w n i d).work := by
  have bound := extendLoop_spec w d (n-d-i) i 0
  have range := seek_spec (fun j => w j ≠ w (j+d)) i (n-d-i)
  unfold extensionCall
  exact ⟨extension_frames w (by omega) (Nat.zero_le _), index_fits (by omega),
    index_fits (by omega)⟩

def GridFrames (n : Nat) : Nat → Nat → Nat → Nat → Timed Nat → Prop
  | x, y, 0, k, out =>
    Fits n 1 x ∧ Fits n 1 y ∧ Fits n 1 k ∧ Fits n 2 (k+1) ∧ out = ⟨k, k+1⟩
  | x, y, m+1, k, out =>
    Fits n 1 x ∧ Fits n 1 y ∧ Fits n 1 (m+1) ∧ Fits n 1 k ∧ Fits n 2 (k+1) ∧
    if x = y then out = ⟨k, k+1⟩ else GridFrames n (x/2) (y/2) m (k+1) out

private theorem grid_frames {x y m k : Nat} (hn : 0 < n) (hx : x ≤ n) (hy : y ≤ n)
    (limit : m+k ≤ n) : GridFrames n x y m k (gridLoop x y m k) := by
  induction m generalizing x y k with
  | zero => exact ⟨index_fits hx, index_fits hy, index_fits (by omega),
      scaled_fits (k := 1) (by omega), rfl⟩
  | succ m ih =>
    rw [GridFrames, gridLoop]
    refine ⟨index_fits hx, index_fits hy, index_fits (by omega),
      index_fits (by omega), scaled_fits (k := 1) (by omega), ?_⟩
    split
    · rfl
    · exact ih (by omega) (by omega) (by omega)

theorem grid_space (hp : 0 < p) (pn : p ≤ n) (hi : i ≤ n) (hq : q ≤ n) :
    GridFrames n i q (p.log2+1) 0 (gridLoop i q (p.log2+1) 0) ∧
    Fits n 1 (gridLoop i q (p.log2+1) 0).value ∧ Fits n 2 (gridLoop i q (p.log2+1) 0).work := by
  have levels := (Nat.log2_lt (by omega : p ≠ 0)).mpr (Nat.lt_pow_self (a := 2) (n := p) (by decide))
  have limit := changes_le_scales i q (p.log2+1)
  refine ⟨grid_frames (by omega) hi hq (by omega), ?_⟩
  rw [gridLoop_spec]
  exact ⟨index_fits (by dsimp only; omega), scaled_fits (k := 1) (by dsimp only; omega)⟩

/-! ## Candidate input and output buffers -/

def PairFits (n : Nat) (out : Option (Nat × Nat)) : Prop :=
  ∀ a G, out = some (a,G) → Fits n 1 a ∧ Fits n 1 G

/-- Every accessed cell has base `cell * bandScale b ≤ n`. This gives
the bounds of `CellFits` on the candidate procedure's internal buffers. -/
def ReadFits (w : Nat → α) (n b cell rank : Nat) : Prop :=
  bandScale b ≤ n ∧ cell * bandScale b ≤ n ∧ CellFits w n b cell ∧ rank < 112 ∧
  PairFits n (readPair w n b cell rank).value ∧ Fits n 13 (readPair w n b cell rank).work

theorem read_space (w : Nat → α) (hn : 0 < n) (hL : bandScale b ≤ n)
    (hF : cell * bandScale b ≤ n) (hr : rank < 112) : ReadFits w n b cell rank := by
  have cost := readPair_work w n b cell rank
  refine ⟨hL, hF, cell_fits w hn hL hF, hr, ?_, scaled_fits (k := 12) (by omega)⟩
  intro a G hit
  exact (cells_fit w n b cell).2 a G (List.mem_of_getElem? hit)

def RankFits (w : Nat → α) (n d H : Nat) : Prop :=
  let b := bucket d
  let cell := H / scale d
  Fits n 4 b ∧ bandScale b ≤ n ∧ cell * bandScale b ≤ n ∧ CellFits w n b cell ∧
  (∀ rank, (rankCall w n d H).value = some rank → rank < 112) ∧
  Fits n 13 (rankCall w n d H).work

private theorem bucket_bounds (hd : 0 < d) (dn : d ≤ n) (hH : H ≤ n) :
    bandScale (bucket d) ≤ n ∧ H / scale d * bandScale (bucket d) ≤ n := by
  rw [bandScale_bucket hd]
  exact ⟨Nat.le_trans (scale_le hd) dn, Nat.le_trans (Nat.div_mul_le_self ..) hH⟩

theorem rank_space (w : Nat → α) (hd : 0 < d) (dn : d ≤ n) (hH : H ≤ n) :
    RankFits w n d H := by
  have cost := rankCall_work w n H hd
  have count := bucket_count hd
  obtain ⟨hL, hF⟩ := bucket_bounds hd dn hH
  refine ⟨scaled_fits (k := 3) (by omega), hL, hF, cell_fits w (by omega) hL hF, ?_,
    scaled_fits (k := 12) (by omega)⟩
  intro rank found
  rw [rankCall_value] at found
  exact (rankOf_spec found).1

/-! ## Source search -/

variable {s : Slots}

/-- Even an attempt to read a pending residue produces a bounded window.
The subtraction in `recoverCell` can never increase the cell index. -/
def NearFits (w : Nat → α) (n i d : Nat) (s : Slots) (b : Nat) : Prop :=
  Fits n 4 b ∧ Fits n 1 (bandScale b) ∧ PairFits n (nearCall w n i d s b).value ∧
  Fits n 13 (nearCall w n i d s b).work ∧
  ∀ f, (s b).pending = some f →
    f.Valid ∧ ReadFits w n b (recoverCell (i / bandScale b) f.residue) f.rank

private theorem near_space (ok : Records w n i s) (hi : i ≤ n)
    (hd : 0 < d) (dn : d ≤ n) (hb : b ≤ bucket d) : NearFits w n i d s b := by
  have count := bucket_count hd
  have hL : bandScale b ≤ n := by
    apply Nat.le_trans _ (bucket_bounds hd dn hi).1
    exact Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right hb)
  have cost := nearCall_work w n i d s b
  refine ⟨scaled_fits (k := 3) (by omega), index_fits hL, ?_,
    scaled_fits (k := 12) (by omega), ?_⟩
  · intro a G selected
    rw [nearCall_value] at selected
    obtain ⟨_, _, _, ev, _, past, _⟩ := ok.pending.witness (nearEntry_iff.mp selected).1
    have := ev.stop
    exact ⟨index_fits (by omega), index_fits (by omega)⟩
  · intro f pending
    have valid := (ok.valid b).1 f pending
    refine ⟨valid, read_space w (by omega) hL ?_ valid.1⟩
    apply Nat.le_trans _ (Nat.le_trans (Nat.div_mul_le_self i (bandScale b)) hi)
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

/-- Bound the index and work accumulator even on the unsuccessful suffix
of the source search. The first successful record returns immediately. -/
def PickFrames (w : Nat → α) (n i d : Nat) (s : Slots) :
    Nat → Nat → Timed (Option (Nat × Nat)) → Prop
  | 0, acc, out => Fits n 17 acc ∧ out = ⟨none, acc⟩
  | b+1, acc, out =>
    let u := nearCall w n i d s b
    let next := acc + u.work
    Fits n 4 (b+1) ∧ Fits n 17 acc ∧ NearFits w n i d s b ∧ Fits n 17 next ∧
    match u.value with
    | some pair => out = ⟨some pair, next⟩
    | none => PickFrames w n i d s b next out

private theorem pick_frames (ok : Records w n i s) (hi : i ≤ n)
    (hd : 0 < d) (dn : d ≤ n) (hb : b ≤ bucket d + 1)
    (budget : acc + 2633 * total bandScale b + b ≤ 65536*n) :
    PickFrames w n i d s b acc (pickLoop (nearCall w n i d s) b acc) := by
  have count := bucket_count hd
  induction b generalizing acc with
  | zero => exact ⟨scaled_fits (k := 16) (by omega), rfl⟩
  | succ b ih =>
    have cost := nearCall_work w n i d s b
    rw [total] at budget
    rw [PickFrames, pickLoop]
    refine ⟨scaled_fits (k := 3) (by omega), scaled_fits (k := 16) (by omega),
      near_space ok hi hd dn (by omega), scaled_fits (k := 16) (by omega), ?_⟩
    dsimp only
    cases (nearCall w n i d s b).value with
    | none => exact ih (by omega) (by omega)
    | some pair => rfl

def SourceFits (w : Nat → α) (n i d : Nat) (s : Slots) : Prop :=
  let out := sourceCall w n i d s
  PickFrames w n i d s (bucket d + 1) 0 out ∧ PairFits n out.value ∧ Fits n 17 out.work

theorem source_space (ok : Records w n i s) (hi : i ≤ n) (hd : 0 < d) (dn : d ≤ n) :
    SourceFits w n i d s := by
  have span := pending_span hd
  have count := bucket_count hd
  have bound := sourceCall_work w n i d s
  refine ⟨pick_frames ok hi hd dn (Nat.le_refl _) (by omega), ?_,
    scaled_fits (k := 16) (by omega)⟩
  intro a G selected
  rw [sourceCall_value] at selected
  obtain ⟨b, hb, hit⟩ := pick_some selected
  have valid := (near_space ok hi hd dn (by omega : b ≤ bucket d)).2.2.1
  exact valid a G (by rw [nearCall_value]; exact hit)

/-! ## The other three candidate call sites -/

def JumpFits (w : Nat → α) (n d H i : Nat) (saved : Option Target) : Prop :=
  Fits n 1 (jumpCall w n d H i saved).value ∧ Fits n 13 (jumpCall w n d H i saved).work ∧
  ∀ t, saved = some t → t.Valid ∧ Fits n 4 (i / scale d + t.delta) ∧
    Fits n 12 (t.units * quantum d) ∧
    (1 < d ∧ i / scale d + t.delta = H / scale d →
      ReadFits w n (bucket d) (H / scale d) t.rank)

theorem jump_space (ok : Records w n i s) (hi : i ≤ n) (hd : 0 < d) (dn : d ≤ n)
    (bound : H + jump w n d H i (s (bucket d)).saved ≤ n) :
    JumpFits w n d H i (s (bucket d)).saved := by
  have work := jumpCall_work w n d H i (s (bucket d)).saved
  refine ⟨?_, scaled_fits (k := 12) (by omega), ?_⟩
  · rw [jumpCall_value]
    exact index_fits (by omega)
  intro t saved
  have valid := (ok.valid (bucket d)).2 t saved
  have delta := valid.2.1
  have small := valid.2.2
  have := Nat.div_le_self i (scale d)
  have units := Nat.mul_le_mul (show t.units ≤ 2048 by omega)
    (show quantum d ≤ n by unfold quantum; omega)
  obtain ⟨hL, hF⟩ := bucket_bounds hd dn (by omega : H ≤ n)
  exact ⟨valid, scaled_fits (k := 3) (by omega), scaled_fits (k := 11) units,
    fun _ => read_space w (by omega) hL hF valid.1⟩

def PushFits (w : Nat → α) (n d H : Nat) : Prop :=
  Fits n 13 (pushCall w n d H).work ∧ (1 < d → RankFits w n d H)

theorem push_space (w : Nat → α) (hd : 0 < d) (dn : d ≤ n) (hH : H ≤ n) :
    PushFits w n d H := by
  have work := pushCall_work w n d H
  exact ⟨scaled_fits (k := 12) (by omega), fun _ => rank_space w hd dn hH⟩

/-- In particular the raw translated coordinate is small, including
when the target is rejected before attempting to compute a rank. -/
def InstallFits (w : Nat → α) (n i d H q : Nat) (src : Option (Nat × Nat)) : Prop :=
  Fits n 13 (installCall w n i d H q src).work ∧
  ∀ a G, src = some (a,G) →
    let J := target G H d
    Fits n 1 a ∧ Fits n 1 G ∧ Fits n 1 (i-G) ∧ Fits n 1 J ∧ Fits n 2 (J+a) ∧
    (q ≤ J ∧ J+a ≤ H+d → RankFits w n a J)

theorem install_space (ok : Records w n i s) (adv : Advance w n i d H q) :
    InstallFits w n i d H q (sourceCall w n i d s).value := by
  have work := installCall_work w n i d H q s
  have start := adv.start
  have stop := adv.stop
  rw [sourceCall_value]
  refine ⟨scaled_fits (k := 12) (by omega), ?_⟩
  intro a G src
  obtain ⟨_, _, prior, _, _⟩ := ok.pending.source_sound adv.least src
  have past := prior.hn
  have endpoint := prior.stop
  have coord := (target_spec (by omega : G ≤ H) adv.least.1.1).2.1
  exact ⟨index_fits (by omega), index_fits (by omega), index_fits (by omega),
    index_fits (by omega), scaled_fits (k := 1) (by omega),
    fun _ => rank_space w prior.least.1.1 (by omega) (by omega)⟩

/-! ## Cover the actual costed loop -/

variable {st : State} {weights next : Nat → Nat}

def StepBuffers (w : Nat → α) (n p : Nat) (st : State) (d : Nat) : Prop :=
  let s := readSlot st.table
  let ext := extensionCall w n st.cut d
  let saved := (s (bucket d)).saved
  let q := ext.value + (jumpCall w n d ext.value st.cut saved).value
  let grid := gridLoop st.cut q (p.log2+1) 0
  StepFits w n p st d ∧ SourceFits w n st.cut d s ∧
  (ExtensionFrames w n d (n-d-st.cut) st.cut 0 ext ∧ Fits n 1 ext.value ∧ Fits n 1 ext.work) ∧
  JumpFits w n d ext.value st.cut saved ∧ PushFits w n d ext.value ∧
  InstallFits w n st.cut d ext.value q (sourceCall w n st.cut d s).value ∧
  (GridFrames n st.cut q (p.log2+1) 0 grid ∧ Fits n 1 grid.value ∧ Fits n 2 grid.work) ∧
  Fits n 19 (stepCall w n p st.cut st.table d).work ∧
  Fits n 240 (stepCall w n p st.cut st.table d).value.table

theorem step_buffers (pr : Problem w n p r) (inv : Invariant w n p r st)
    (before : st.cut < r) (eq : mu w n st.cut = d) : StepBuffers w n p st d := by
  have hd : Least (Local w n st.cut) d := eq ▸ mu_spec w pr.positive _
  have pos := hd.1.1
  have hi := Nat.le_trans inv.bound pr.first.1.1
  have hp := pr.period.1.1
  have pn := pr.period.1.2.1
  obtain ⟨dp, _, room⟩ := pr.before inv.start before hd
  have dn : d ≤ n := by omega
  obtain ⟨adv, new, _⟩ := step_correct pr inv before hd
  have stop := adv.stop
  let nxt := step w n p st.cut st.table d
  have finish : nxt.cut ≤ n := Nat.le_trans new.bound pr.first.1.1
  have cost := stepCall_work (table := st.table) pr.period hi eq
  have bound := stepUnits_le pos (nxt.cut-st.cut) (changes st.cut nxt.cut (p.log2+1))
  have levels := (Nat.log2_lt (by omega : p ≠ 0)).mpr (Nat.lt_pow_self (a := 2) (n := p) (by decide))
  have moved := changes_le_scales st.cut nxt.cut (p.log2+1)
  have affordable : Fits n 19 (stepCall w n p st.cut st.table d).work := by
    dsimp only at cost
    unfold nxt at finish bound moved
    exact scaled_fits (k := 18) (by omega)
  refine ⟨step_fits pr inv before hd, source_space inv.records hi pos dn,
    extension_space w pos (Nat.le_of_lt room), ?_⟩
  simp only [extensionCall_value, jumpCall_value, stepCall_value]
  exact ⟨jump_space inv.records hi pos dn finish, push_space w pos dn (by omega),
    install_space inv.records adv, grid_space hp pn hi finish, affordable,
    table_fits hp pn new.space⟩

/-- Each cut is in range and each local query comes with the register
bounds for its actual subcalls. Nonterminal frames also cover the
transition buffers and the next frame. -/
def BufferFrames (w : Nat → α) (n p : Nat) : Nat → State → Prop
  | 0, _ => False
  | fuel+1, st =>
    let query := localPeriod w n p st.cut
    st.cut ≤ n ∧ LocalFits w n p st.cut ∧
    Fits n 1 query.value ∧ Fits n 7 query.work ∧
    if query.value = p then True
    else StepBuffers w n p st query.value ∧
      BufferFrames w n p fuel (stepCall w n p st.cut st.table query.value).value

private theorem buffer_frames (pr : Problem w n p r) (inv : Invariant w n p r st)
    (follows : Follows w n p weights next r fuel st) :
    BufferFrames w n p fuel st := by
  have pn := pr.period.1.2.1
  induction follows with
  | @stop _ st _ equal =>
    have hi := Nat.le_trans inv.bound pr.first.1.1
    have cost := localPeriod_work pr.period hi
    rw [equal] at cost
    rw [BufferFrames]
    simp only [localPeriod_eq pr.period hi, equal, ↓reduceIte]
    exact ⟨hi, local_space pr.period hi, index_fits pn,
      scaled_fits (k := 6) (by omega), trivial⟩
  | @move _ st before diff _ _ _ _ ih =>
    have hi := Nat.le_trans inv.bound pr.first.1.1
    have cost := localPeriod_work pr.period hi
    have hd := mu_spec w pr.positive st.cut
    have dp := (pr.before inv.start before hd).1
    have step := (step_correct pr inv before hd).2.1
    rw [BufferFrames]
    simp only [localPeriod_eq pr.period hi, diff, ↓reduceIte, stepCall_value]
    exact ⟨hi, local_space pr.period hi, index_fits (by omega),
      scaled_fits (k := 6) (by omega), step_buffers pr inv before rfl, ih step⟩

def ScanBuffers (w : Nat → α) (n : Nat) : Prop :=
  let gp := period w n
  let init := startCall w n gp.value
  Fits n 6 gp.work ∧ Fits n 7 init.work ∧ BufferFrames w n gp.value n init.value

theorem scan_buffers (w : Nat → α) (hn : 0 < n) : ScanBuffers w n := by
  have pr : Problem w n (globalPeriod w n) (leftmostCut w n) :=
    ⟨globalPeriod_spec w hn, leftmostCut_correct w hn⟩
  have gp := period_work w hn
  have start := startCall_work pr.period
  simp only [ScanBuffers, period_eq w hn, startCall_value pr.period]
  exact ⟨scaled_fits (k := 5) (by omega), scaled_fits (k := 6) (by omega),
    buffer_frames pr (initial_valid pr) pr.follows⟩

end Leftmost.TimedScan

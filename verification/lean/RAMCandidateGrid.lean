import RAMCandidateReport
import RAMScale

/-!
# A single loop for the 56 grid anchors

The program stores the seven window parameters, a countdown, and the
records already collected. It visits the rightmost complete anchor
first and prepends each new batch. The resulting table has exactly the
forward order of the specification, including repeated records. Every
unvisited anchor needs at most four more words.
-/

namespace Leftmost.RAM.Candidate.Grid

open Window

structure Cell where
  n : Nat
  b : Nat
  index : Nat

def Cell.base (x : Cell) := x.index * bandScale x.b
def Cell.low (x : Cell) := x.base - 4 * bandScale x.b
def Cell.high (x : Cell) := min x.n (x.base + 3 * bandScale x.b)

def Cell.header (x : Cell) :=
  [x.low, x.high, x.base, bandScale x.b, bandWidth x.b, bandLo x.b, bandHi x.b]

def block (w : Nat → Nat) (x : Cell) (j : Nat) : List (Nat × Nat) :=
  anchor w x.low x.high x.base (bandScale x.b) (x.low + j * bandWidth x.b)
    (bandWidth x.b) (bandLo x.b) (bandHi x.b)

/-- Only complete anchor blocks can emit any records. -/
def Cell.count (x : Cell) := min 56 ((x.high - x.low) / bandWidth x.b)

private theorem incomplete (w : Nat → Nat) (x : Cell) {j : Nat} (past : x.count ≤ j)
    (hj : j < 56) : block w x j = [] := by
  unfold block anchor
  split
  · have room : (j + 1) * bandWidth x.b ≤ x.high - x.low := by
      rw [Nat.succ_mul]
      omega
    have := (Nat.le_div_iff_mul_le (bandWidth_pos x.b)).mpr room
    unfold Cell.count at past
    omega
  · rfl

/-- Dropping the inactive suffix preserves the entire ordered table. -/
theorem complete_grid (w : Nat → Nat) (x : Cell) :
    (List.range x.count).flatMap (block w x) = (List.range 56).flatMap (block w x) := by
  suffices ∀ j, x.count ≤ j → j ≤ 56 →
      (List.range x.count).flatMap (block w x) = (List.range j).flatMap (block w x) from
    this 56 (Nat.min_le_left _ _) (Nat.le_refl _)
  intro j low high
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero low]
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le low with eq | lt
    · rw [eq]
    have blank := incomplete w x (j := j) (by omega) (by omega)
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, blank,
      List.flatMap_nil, List.append_nil]
    exact ih (by omega) (by omega)

/-- Beyond cell `n+4` even the leftmost grid point is past the
end of the input. Every anchor is then inactive. -/
private theorem empty_grid (w : Nat → Nat) (x : Cell) (far : x.n + 4 < x.index) :
    pairs (TimedScan.cells w x.n x.b x.index).value = [] := by
  have outside : x.n < x.low := by
    rw [Cell.low, Cell.base, ← Nat.sub_mul]
    exact Nat.lt_of_lt_of_le (by omega)
      (Nat.le_mul_of_pos_right _ (bandScale_pos x.b))
  have blank (j : Nat) : block w x j = [] := by
    have : x.high ≤ x.n := Nat.min_le_left _ _
    unfold block
    rw [anchor, ite_eq_right (by omega)]
  rw [TimedScan.cells_value]
  change pairs ((List.range 56).flatMap (block w x)) = []
  rw [show block w x = fun _ => [] from funext blank]
  simp [pairs]

/-- Clipping the cell number before the multiplication bounds the
window coordinates independently of the caller's register width. -/
theorem cap_eq (w : Nat → Nat) (n b c : Nat) :
    pairs (TimedScan.cells w n b (min (n+5) c)).value =
      pairs (TimedScan.cells w n b c).value := by
  rcases Nat.le_total c (n+5) with small | large
  · rw [Nat.min_eq_right small]
  · rw [Nat.min_eq_left large]
    exact (empty_grid w ⟨n,b,n+5⟩ (by dsimp only; omega)).trans
      (empty_grid w ⟨n,b,c⟩ (by dsimp only; omega)).symm

structure State where
  cell : Cell
  todo : Nat
  acc : List Nat

def args (x : State) := x.todo :: (x.cell.header ++ x.acc)
def out (a : Tape) (x : State) :=
  pairs ((List.range x.todo).flatMap (block a.w x.cell)) ++ x.acc
def fee (_ : Tape) (x : State) := bandScale x.cell.b
def cost (a : Tape) (x : State) := (x.todo + 1) * (fee a x + 1)

structure Valid (k : Nat) (a : Tape) (x : State) : Prop where
  size : x.cell.n = a.n
  scale : bandScale x.cell.b ≤ a.n
  header : Bound a.n k x.cell.header
  todo : x.todo ≤ 56
  length : x.acc.length + 4 * x.todo ≤ 224
  data : ∀ z ∈ x.acc, Fits a.n 1 z

def step (a : Tape) (x : State) : Sum (List Nat) State :=
  if x.todo = 0 then .inl x.acc
  else .inr ⟨x.cell, x.todo - 1, pairs (block a.w x.cell (x.todo - 1)) ++ x.acc⟩

theorem pairs_length (xs : List (Nat × Nat)) : (pairs xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (x.1 :: x.2 :: pairs xs).length = _
    simp only [List.length_cons, ih]
    omega

theorem cells_data (w : Nat → Nat) (n b c : Nat) :
    (pairs (TimedScan.cells w n b c).value).length ≤ 224 ∧
    ∀ z ∈ pairs (TimedScan.cells w n b c).value, Fits n 1 z := by
  obtain ⟨len, safe⟩ := TimedScan.cells_fit w n b c
  refine ⟨by rw [pairs_length]; omega, ?_⟩
  intro z m
  obtain ⟨⟨d,H⟩, mem, hit⟩ := List.mem_flatMap.mp m
  have hs := safe d H mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl
  · exact hs.1
  · exact hs.2

private theorem block_data (w : Nat → Nat) (x : Cell) (j : Nat) (hj : j < 56) :
    (pairs (block w x j)).length ≤ 4 ∧ ∀ z ∈ pairs (block w x j), Fits x.n 1 z := by
  have len : (block w x j).length ≤ 2 := anchor_length ..
  refine ⟨by rw [pairs_length]; omega, ?_⟩
  intro z hit
  obtain ⟨p, hp, eq⟩ := List.mem_flatMap.mp hit
  apply (cells_data w x.n x.b x.index).2 z
  rw [TimedScan.cells_value]
  exact List.mem_flatMap.mpr ⟨p, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, hp⟩, eq⟩

private theorem capacity {k : Nat} {a : Tape} {x : State} (h : Valid k a x) :
    Bound a.n (max k 232) (args x) := by
  refine ⟨?_, ?_⟩
  · have := h.length
    rw [args, List.length_cons, List.length_append]
    change 7 + x.acc.length + 1 ≤ _
    omega
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | m
    · exact ((Fits.lit a.n 56).down h.todo).mono (Nat.le_trans (by decide) (Nat.le_max_right _ _))
    rcases List.mem_append.mp m with header | data
    · exact (h.header.2 _ header).mono (Nat.le_max_left _ _)
    · exact (h.data _ data).mono (by omega)

private theorem law (k : Nat) : Law (Valid k) out cost fee step := by
  rintro a ⟨cell,todo,acc⟩ h
  obtain ⟨size, scale, header, left, length, data⟩ := h
  cases todo with
  | zero => simp [step, out, pairs, cost, fee]
  | succ j =>
    change j+1 ≤ 56 at left
    change acc.length + 4 * (j+1) ≤ 224 at length
    obtain ⟨len, bound⟩ := block_data a.w cell j left
    simp only [step, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    refine ⟨⟨size, scale, header, by dsimp only; omega, ?_, ?_⟩, ?_, ?_⟩
    · simp only [List.length_append]; omega
    · intro z hit
      rcases List.mem_append.mp hit with m | m
      · exact size ▸ bound _ m
      · exact data _ m
    · simp only [out, List.range_succ, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, pairs, List.append_assoc]
    · simp only [cost, fee, Nat.succ_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
        Nat.le_refl]

private theorem low_bound {b n : Nat} (h : bandScale b ≤ n) : bandLo b ≤ 8 * n := by
  have := twice_bandWidth_le b
  have small : bandWidth b ≤ n := by omega
  have := Nat.mul_le_mul (by omega : b % 8 ≤ 7) small
  unfold bandLo
  omega

private def body (gs : ProbeImpl) (left : LeftEndImpl) (right : RightEndImpl)
    (test : TestSameImpl) (k : Nat) : Impl args (Valid k) (fun a x => tag args (step a x)) fee := by
  intro width
  let C := context args (Valid k) fee width
  have todo : Num C (fun i => i.2.todo) := Num.reg C 0 (fun _ => rfl)
  have low : Num C (fun i => i.2.cell.low) := Num.reg C 1 (fun _ => rfl)
  have high : Num C (fun i => i.2.cell.high) := Num.reg C 2 (fun _ => rfl)
  have base : Num C (fun i => i.2.cell.base) := Num.reg C 3 (fun _ => rfl)
  have scale : Num C (fun i => bandScale i.2.cell.b) := Num.reg C 4 (fun _ => rfl)
  have h : Num C (fun i => bandWidth i.2.cell.b) := Num.reg C 5 (fun _ => rfl)
  have lo : Num C (fun i => bandLo i.2.cell.b) := Num.reg C 6 (fun _ => rfl)
  have hi : Num C (fun i => bandHi i.2.cell.b) := Num.reg C 7 (fun _ => rfl)
  -- The accumulator can be long. The register count of the whole frame
  -- is independent of the widths of the countdown and window fields.
  have todo := todo.narrow (k := 6) (fun i hi =>
    (Fits.lit (C.a i).n 56).down hi.1.todo)
  have low := low.narrow (k := k) (fun _ hi => hi.1.header.head)
  have high := high.narrow (k := k) (fun _ hi => (hi.1.header.drop 1).head)
  have base := base.narrow (k := k) (fun _ hi => (hi.1.header.drop 2).head)
  have scale := scale.narrow (k := k) (fun _ hi => (hi.1.header.drop 3).head)
  have h := h.narrow (k := k) (fun _ hi => (hi.1.header.drop 4).head)
  have lo := lo.narrow (k := k) (fun _ hi => (hi.1.header.drop 5).head)
  have hi := hi.narrow (k := k) (fun _ hi => (hi.1.header.drop 6).head)
  have acc : Can C (fun i => i.2.acc) := (Can.input C).drop 8
  have header : Can C (fun i => i.2.cell.header) := ((Can.input C).drop 1).take 7
  have j := todo.sub (Num.lit C 1)
  have records : Can C (fun i => pairs (block i.1.w i.2.cell (i.2.todo - 1))) := by
    -- A probe searches at most h offsets, even though subsequent
    -- extensions may traverse the entire window of length 7*L.
    refine anchor_words gs left right test low high base scale
      (low.add (j.mul h)) h lo hi ?_ ⟨8, ?_⟩ ⟨1, ?_⟩
    · intro i ok
      have size := ok.1.size
      exact ⟨Nat.le_add_right _ _, Nat.le_trans (Nat.min_le_left _ _) (Nat.le_of_eq size),
        low_bound ok.1.scale, bandHi_le _⟩
    · intro i _
      have := twice_bandWidth_le i.2.cell.b
      dsimp only [Cell.low, Cell.high, C, context, fee]
      omega
    · intro i _
      dsimp only [C, context, fee]
      split
      · exact Nat.zero_le _
      · rename_i long
        unfold bandWidth at long ⊢
        omega
  have prefixWords := (Num.lit C 1).cons (j.cons header)
  have advance := prefixWords.append (records.append acc)
  have final := (Num.lit C 0).cons acc
  apply Can.congr (Can.ite (todo.eq (Num.lit C 0)) (final.on _) (advance.on _))
  intro i _
  dsimp only [step]
  split <;> rfl

def impl (gs : ProbeImpl) (left : LeftEndImpl) (right : RightEndImpl) (test : TestSameImpl)
    (k : Nat) : Impl args (Valid k) out cost :=
  Impl.loop ⟨max k 232, fun _ _ h => capacity h⟩ (law k) (body gs left right test k)

end Leftmost.RAM.Candidate.Grid

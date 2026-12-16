import RAMMachine

/-!
# Individual moves of the word machine

All statements about reversal and concatenation below describe end states
of sequences of single-cell moves. Neither operation is an instruction.
-/

namespace Leftmost.RAM.Machine

variable {C : Config} {r : List Frame} {x y z : List Nat} {p : Code}
variable {n k j : Nat} {w : Nat → Nat} {same : Nat → Nat → Bool}

theorem idx_lt (hn : n ≠ 0) (i : Nat) : idx n i < n := by
  unfold idx
  split <;> omega

/-- Agreement of the truncated ALU and the source operation whenever
the source output fits. In particular, a nonzero left operand makes
any shift by at least the word size overflow. -/
theorem alu_eq (hs : Agree same w n) {op : Bin} {a b : Nat}
    (h : Fits n k (Bin.run w n op a b)) :
    alu same n (k * (n.log2 + 1)) op a b = Bin.run w n op a b := by
  unfold alu word
  cases op <;> try exact Nat.mod_eq_of_lt h
  · change Fits n k (a <<< b) at h
    change (if b < k * (n.log2 + 1) then a <<< b else 0) % _ = a <<< b
    split
    · exact Nat.mod_eq_of_lt h
    · rename_i large
      by_cases zero : a = 0
      · simp [zero, Nat.shiftLeft_eq]
      · unfold Fits at h
        rw [Nat.shiftLeft_eq] at h
        have := Nat.le_mul_of_pos_left (2^b) (show 0 < a by omega)
        have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_gt large)
        omega
  · apply Eq.trans _ (Nat.mod_eq_of_lt h)
    cases n with
    | zero => simp [idx, Bin.run]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Bin.run,
        hs _ _ (idx_lt (by omega) a) (idx_lt (by omega) b)]

theorem empty_bound : Bound n k [] := by simp [Bound]

private theorem rev_bound (h : Bound n k x) : Bound n k x.reverse :=
  ⟨by simpa using h.1, fun _ m => h.2 _ (List.mem_reverse.mp m)⟩

private theorem app_bounds (h : Bound n k (x ++ y)) : Bound n k x ∧ Bound n k y := by
  have := h.1
  rw [List.length_append] at this
  exact ⟨⟨by omega, fun _ m => h.2 _ (List.mem_append.mpr (.inl m))⟩,
    ⟨by omega, fun _ m => h.2 _ (List.mem_append.mpr (.inr m))⟩⟩

private theorem rev_bounds (h : Bound n k (x.reverse ++ y)) : Bound n k x ∧ Bound n k y := by
  have := app_bounds h
  exact ⟨by simpa using rev_bound this.1, this.2⟩

private theorem rev_cons (a : Nat) :
    (a :: x).reverse ++ y = x.reverse ++ (a :: y) := by
  simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

theorem safe_start (s : Stack C r) (l : Label C p) (h : Bound C.n C.k x) :
    Safe C (start p x r) := ⟨l, h, empty_bound, empty_bound, s⟩

theorem safe_finish (s : Stack C r) (h : Bound C.n C.k x) :
    Safe C (finish x r) := ⟨trivial, h, empty_bound, empty_bound, s⟩

private theorem reverse_moves {o : Option Code} (s : Stack C r) (l : PC.Valid C (.reverse o))
    (xy : Bound C.n C.k (x.reverse ++ y)) (hz : Bound C.n C.k z) :
    Runs C ⟨.reverse o, x, y, z, r⟩ ⟨.drain o, x.reverse ++ y, z, [], r⟩
      (x.length + 1) := by
  induction x generalizing y with
  | nil =>
    have l' : PC.Valid C (.drain o) := by cases o <;> exact l
    exact Runs.one ⟨l, empty_bound, xy, hz, s⟩ rfl ⟨l', xy, hz, empty_bound, s⟩
  | cons a x ih =>
    obtain ⟨hx, hy⟩ := rev_bounds xy
    rw [rev_cons] at xy ⊢
    exact (ih xy).pre ⟨l, hx, hy, hz, s⟩ rfl

private theorem drain_moves (s : Stack C r) (xy : Bound C.n C.k (x.reverse ++ y)) :
    Runs C ⟨.drain none, x, y, [], r⟩ (finish (x.reverse ++ y) r) (x.length + 1) := by
  induction x generalizing y with
  | nil =>
    exact Runs.one ⟨trivial, empty_bound, xy, empty_bound, s⟩ rfl (safe_finish s xy)
  | cons a x ih =>
    obtain ⟨hx, hy⟩ := rev_bounds xy
    rw [rev_cons] at xy ⊢
    exact (ih xy).pre ⟨trivial, hx, hy, empty_bound, s⟩ rfl

private theorem double_moves (s : Stack C r) (l : Label C p)
    (xy : Bound C.n C.k (x.reverse ++ y)) :
    Runs C ⟨.drain (some p), x, y, y, r⟩
      ⟨.drain (some p), [], x.reverse ++ y, x.reverse ++ y, r⟩ x.length := by
  induction x generalizing y with
  | nil => exact ⟨0, Nat.le_refl _, .done ⟨l, empty_bound, xy, xy, s⟩⟩
  | cons a x ih =>
    obtain ⟨hx, hy⟩ := rev_bounds xy
    rw [rev_cons] at xy ⊢
    exact (ih xy).pre ⟨l, hx, hy, hy, s⟩ rfl

/-- Two passes suffice to make the extra copy for a fork or a test. -/
theorem copy_moves (s : Stack C r) (l : Label C p) (hx : Bound C.n C.k x) :
    Runs C ⟨.reverse (some p), x, [], [], r⟩
      ⟨.drain (some p), [], x, x, r⟩ (2 * x.length + 1) := by
  have a := reverse_moves (o := some p) (x := x) (y := []) s l
    (by simpa using rev_bound hx) empty_bound
  have b := double_moves (x := x.reverse) (y := []) s l (by simpa using hx)
  simp only [List.append_nil, List.length_reverse, List.reverse_reverse] at a b
  exact (a.trans b).mono (by omega)

/-- Moving the left result twice prepends it to the right one without
a bulk operation, including in the empty-result case. -/
theorem join_moves (s : Stack C r) (xz : Bound C.n C.k (x ++ z)) :
    Runs C ⟨.reverse none, x, [], z, r⟩ (finish (x ++ z) r) (2 * x.length + 2) := by
  have a := reverse_moves (o := none) (x := x) (y := []) s trivial
    (by simpa using rev_bound (app_bounds xz).1) (app_bounds xz).2
  have b := drain_moves (x := x.reverse) (y := z) s (by simpa using xz)
  simp only [List.append_nil, List.length_reverse, List.reverse_reverse] at a b
  exact (a.trans b).mono (by omega)

private theorem clear_moves (s : Stack C r) (hx : Bound C.n C.k x) (hy : Bound C.n C.k y) :
    Runs C ⟨.clear, x, y, [], r⟩ (finish y.reverse r) (x.length + y.length + 2) := by
  have safe : Safe C ⟨.clear, x, y, [], r⟩ := ⟨trivial, hx, hy, empty_bound, s⟩
  induction x with
  | nil =>
    have a := drain_moves (x := y) (y := []) s (by simpa using rev_bound hy)
    rw [List.append_nil] at a
    exact (a.pre safe rfl).mono (by simp)
  | cons a x ih =>
    exact ((ih hx.tail ⟨trivial, hx.tail, hy, empty_bound, s⟩).pre safe rfl).mono
      (by rw [List.length_cons]; omega)

private theorem skip_moves (s : Stack C r) (limit : j ≤ counter C.root)
    (hx : Bound C.n C.k x) :
    Runs C ⟨.skip j, x, [], [], r⟩ (finish (x.drop j) r) (x.length + 1) := by
  induction j generalizing x with
  | zero =>
    rw [List.drop_zero]
    apply Runs.mono (t := 1) _ (by omega)
    exact Runs.one ⟨limit, hx, empty_bound, empty_bound, s⟩ rfl (safe_finish s hx)
  | succ j ih =>
    cases x with
    | nil =>
      rw [List.drop_nil]
      exact Runs.one ⟨limit, hx, empty_bound, empty_bound, s⟩ rfl (safe_finish s hx)
    | cons a x =>
      rw [List.drop_succ_cons]
      exact (ih (by omega) hx.tail).pre ⟨limit, hx, empty_bound, empty_bound, s⟩ rfl

private theorem pick_moves (s : Stack C r) (limit : j ≤ counter C.root)
    (hx : Bound C.n C.k x) (out : Bound C.n C.k (y.reverse ++ x.take j)) :
    Runs C ⟨.pick j, x, y, [], r⟩ (finish (y.reverse ++ x.take j) r)
      (x.length + (y.reverse ++ x.take j).length + 3) := by
  induction j generalizing x y with
  | zero =>
    simp only [List.take_zero, List.append_nil, List.length_reverse] at out ⊢
    have hy : Bound C.n C.k y := by simpa using rev_bound out
    exact (clear_moves s hx hy).pre ⟨limit, hx, hy, empty_bound, s⟩ rfl
  | succ j ih =>
    cases x with
    | nil =>
      simp only [List.take_nil, List.append_nil, List.length_reverse] at out ⊢
      have hy : Bound C.n C.k y := by simpa using rev_bound out
      exact (clear_moves s hx hy).pre ⟨limit, hx, hy, empty_bound, s⟩ rfl
    | cons a x =>
      have hy := (rev_bounds out).1
      rw [List.take_succ_cons, ← rev_cons a] at out ⊢
      have safe : Safe C ⟨.pick (j+1), a::x, y, [], r⟩ := ⟨limit, hx, hy, empty_bound, s⟩
      exact ((ih (by omega) hx.tail out).pre safe rfl).mono (by rw [List.length_cons]; omega)

/-- Uniform instruction budget for the administrative steps of any
constructor, including the two copies used to implement `fan`. -/
def factor (k : Nat) := 4 * k + 8

theorem prim_moves {op : Prim} (hs : Agree C.same w C.n) (s : Stack C r)
    (l : Label C (.prim op)) (lim : counter (.prim op) ≤ counter C.root)
    (hx : Bound C.n C.k x) (out : Bound C.n C.k (Prim.run w C.n op x)) :
    Runs C (start (.prim op) x r) (finish (Prim.run w C.n op x) r) (factor C.k) := by
  have safe := safe_start s l hx
  have len := hx.1
  have fee := out.1
  unfold factor
  cases op with
  | id => exact (Runs.one safe rfl (safe_finish s hx)).mono (by omega)
  | nil => exact ((clear_moves s hx empty_bound).pre safe rfl).mono (by simp; omega)
  | lit a =>
    change Bound C.n C.k [a] at out
    have ok : word C.width a = a := Nat.mod_eq_of_lt (out.2 a (.head _))
    have instr : C.step (start (.prim (.lit a)) x r) = some ⟨.clear, x, [a], [], r⟩ := by
      change some (State.mk .clear x [word C.width a] [] r) = _
      rw [ok]
    exact ((clear_moves s hx out).pre safe instr).mono (by simp; omega)
  | bin op =>
    let a := x.headD 0
    let b := x.tail.headD 0
    change Bound C.n C.k [Bin.run w C.n op a b] at out
    have ok := alu_eq hs (op := op) (a := a) (b := b) (out.2 _ (.head _))
    have instr : C.step (start (.prim (.bin op)) x r) =
        some ⟨.clear, x, [Bin.run w C.n op a b], [], r⟩ := by
      change some (State.mk .clear x [alu C.same C.n (C.k * (C.n.log2 + 1)) op a b] [] r) = _
      rw [ok]
    exact ((clear_moves s hx out).pre safe instr).mono (by simp; omega)
  | take j =>
    change (x.take j).length ≤ C.k at fee
    exact ((pick_moves (j := j) (y := []) s lim hx out).pre safe rfl).mono
      (by simp only [List.reverse_nil, List.nil_append]; omega)
  | drop j => exact ((skip_moves (j := j) s lim hx).pre safe rfl).mono (by omega)

end Leftmost.RAM.Machine

import RAMVMCode
import RAMMachineBounds

/-!
# Static size and direct addresses of the tuple compiler

A fan has the largest fixed instruction overhead. It uses two clones,
a clear and two joins. The allocation along any path grows by at most
two tuple regions per level. No bound on literal data is needed to
locate the directly addressed cells.
-/

namespace Leftmost.RAM.VM

private theorem prim_length (b : Nat) (op : Prim) : (prim b op).length ≤ 11 := by
  cases op <;> simp [prim, binary, operands, dropBlock, Forward.code]

private theorem clone_length (x y : Nat) : (cloneBlock x y).length = 10 := rfl
private theorem join_length (x y : Nat) : (joinBlock x y).length = 10 := rfl
private theorem drop_length (x y : Nat) : (dropBlock x y).length = 11 := rfl

/-- The number of instructions before appending the final halt. -/
theorem emit_length (k b : Nat) (p : Code) :
    (emit k b p).length ≤ 41 * Machine.nodeCount p := by
  induction p generalizing b with
  | prim op =>
    have := prim_length b op
    simp only [emit, Machine.nodeCount]
    omega
  | seq p q ih jh =>
    simp only [emit, List.length_append, Machine.nodeCount]
    have := ih b
    have := jh b
    omega
  | fan p q ih jh =>
    simp only [emit, pair, List.length_append, List.length_cons, clone_length, join_length,
      Machine.nodeCount]
    have := ih (above k b)
    have := jh (above k (above k b))
    omega
  | cond g p q gh ih jh =>
    simp only [emit, branch, select, List.length_append, List.length_cons, clone_length,
      Machine.nodeCount]
    have := gh (above k b)
    have := ih b
    have := jh b
    omega
  | loop p ih =>
    simp only [emit, repeatBlock, List.length_append, List.length_cons, drop_length,
      Machine.nodeCount]
    have := ih b
    omega

theorem regions_le (p : Code) : regions p ≤ 2 * Machine.depth p + 1 := by
  induction p <;> simp only [regions, Machine.depth] <;> omega

theorem cells_le (k : Nat) (p : Code) :
    cells k p ≤ (2 * Machine.depth p + 1) * (k + 1) :=
  Nat.mul_le_mul_right _ (regions_le p)

def Arg.direct : Arg → List Nat
  | .cell addr => [addr]
  | _ => []

def Dest.direct : Dest → List Nat
  | .cell addr => [addr]
  | _ => []

/-- Static cell operands only. A literal and an indirect reference
through a cursor do not specify a direct address. -/
def Instr.direct : Instr → List Nat
  | .mov dst x => dst.direct ++ x.direct
  | .calc dst _ x y => dst.direct ++ x.direct ++ y.direct
  | .zero x _ => x.direct
  | .back _ | .halt => []

def DirectIn (lo hi : Nat) (p : List Instr) : Prop :=
  ∀ op ∈ p, ∀ i ∈ op.direct, lo ≤ i ∧ i < hi

variable {lo hi a b k : Nat}

private theorem direct_append {p q : List Instr} :
    DirectIn lo hi (p ++ q) ↔ DirectIn lo hi p ∧ DirectIn lo hi q := by
  constructor
  · intro h
    exact ⟨fun op hp => h op (List.mem_append_left _ hp),
      fun op hq => h op (List.mem_append_right _ hq)⟩
  · rintro ⟨a, b⟩ op h
    exact (List.mem_append.mp h).elim (a op) (b op)

private theorem direct_cons {op : Instr} {p : List Instr} :
    DirectIn lo hi (op :: p) ↔
      (∀ i ∈ op.direct, lo ≤ i ∧ i < hi) ∧ DirectIn lo hi p := by
  simp [DirectIn]

private theorem clone_direct (ha : lo ≤ a) (hb : lo ≤ b) (ua : a < hi) (ub : b < hi) :
    DirectIn lo hi (cloneBlock a b) := by
  simp [DirectIn, cloneBlock, Forward.code, Instr.direct, Arg.direct, Dest.direct, ha, hb, ua, ub]

private theorem join_direct (ha : lo ≤ a) (hb : lo ≤ b) (ua : a < hi) (ub : b < hi) :
    DirectIn lo hi (joinBlock a b) := by
  simp [DirectIn, joinBlock, Forward.code, Instr.direct, Arg.direct, Dest.direct, ha, hb, ua, ub]

private theorem drop_direct (ha : lo ≤ a) (ua : a < hi) :
    DirectIn lo hi (dropBlock a b) := by
  simp [DirectIn, dropBlock, Forward.code, Instr.direct, Arg.direct, Dest.direct, ha, ua]

private theorem prim_direct (op : Prim) (ha : lo ≤ a) (ua : a + 2 < hi) :
    DirectIn lo hi (prim a op) := by
  cases op with
  | drop => exact drop_direct ha (by omega)
  | _ =>
    simp [DirectIn, prim, binary, operands, Instr.direct, Arg.direct, Dest.direct] <;> omega

private theorem child {p q : Code} (h : b + cells k p ≤ hi) (offset : Nat)
    (start : a = b + offset * (k + 1)) (enough : offset + regions q ≤ regions p) :
    a + cells k q ≤ hi := by
  rw [start, cells, Nat.add_assoc, ← Nat.add_mul]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ enough) _) h

private theorem emit_direct (hk : 2 ≤ k) (p : Code) (lower : lo ≤ b)
    (upper : b + cells k p ≤ hi) : DirectIn lo hi (emit k b p) := by
  induction p generalizing b with
  | prim op => exact prim_direct op lower (by have := room upper; omega)
  | seq p q ih jh =>
    rw [emit, direct_append]
    exact ⟨ih lower (child upper 0 (by simp) (by rw [regions]; omega)),
      jh lower (child upper 0 (by simp) (by rw [regions]; omega))⟩
  | fan p q ih jh =>
    have left : above k b + cells k p ≤ hi :=
      child upper 1 (by simp [above]) (by rw [regions]; omega)
    have right : above k (above k b) + cells k q ≤ hi :=
      child upper 2 (by unfold above; omega) (by rw [regions]; omega)
    have lb : lo ≤ above k b := by unfold above; omega
    have rb : lo ≤ above k (above k b) := by unfold above; omega
    have u : b < hi := by have := room upper; omega
    have ul : above k b < hi := by have := room left; omega
    have ur : above k (above k b) < hi := by have := room right; omega
    simp only [emit, pair, direct_append, direct_cons]
    exact ⟨clone_direct lower lb u ul, ih lb left, clone_direct lower rb u ur, jh rb right,
      join_direct lb rb ul ur, by simp [Instr.direct, Arg.direct, Dest.direct, lower, u],
      join_direct lower lb u ul⟩
  | cond g p q gh ih jh =>
    have test : above k b + cells k g ≤ hi :=
      child upper 1 (by simp [above]) (by rw [regions]; omega)
    have lb : lo ≤ above k b := by unfold above; omega
    have u : b < hi := by have := room upper; omega
    have ut := room test
    simp only [emit, branch, select, direct_append, direct_cons]
    exact ⟨clone_direct lower lb u (by omega), gh lb test,
      by simp [Instr.direct, Arg.direct]; omega,
      ih lower (child upper 0 (by simp) (by rw [regions]; omega)),
      by simp [Instr.direct, Arg.direct],
      jh lower (child upper 0 (by simp) (by rw [regions]; omega))⟩
  | loop p ih =>
    have u := room upper
    simp only [emit, repeatBlock, direct_append, direct_cons]
    exact ⟨ih lower upper, by simp [Instr.direct, Arg.direct]; omega,
      drop_direct lower (by omega), by simp [Instr.direct], drop_direct lower (by omega)⟩

/-- Every direct reference in the emitted program stays in its assigned
bank. Two payload cells suffice for the two statically coded operand loads,
whether or not their guards enable them on a particular run. -/
theorem emit_addresses (hk : 2 ≤ k) (b : Nat) (p : Code) :
    ∀ op ∈ emit k b p, ∀ i ∈ op.direct, b ≤ i ∧ i < b + cells k p :=
  emit_direct hk p (Nat.le_refl _) (Nat.le_refl _)

end Leftmost.RAM.VM

import RAMVMCode
import RAMMachineBounds

/-!
# Static size and direct addresses of the tuple compiler

A loop has the largest fixed instruction overhead, with two drop
blocks, one test and one back edge. Allocation along any path grows
by at most one region per level. No bound on literal data is needed to
locate the directly addressed cells.
-/

namespace Leftmost.RAM.VM

private theorem move_length (src b : Nat) : (moveTuple src b).length ≤ 10 := by
  unfold moveTuple
  split <;> simp [cloneBlock, Forward.code]

private theorem prim_length (src b : Nat) (op : Prim) : (prim src b op).length ≤ 11 := by
  have := move_length src b
  cases op <;> simp [prim, binary, operands, dropBlock, Forward.code] <;> omega

private theorem join_length (x y : Nat) : (joinBlock x y).length = 10 := rfl
private theorem drop_length (x y z : Nat) : (dropBlock x y z).length = 11 := rfl

private theorem project_length (k b a j : Nat) : (project k b a j).length ≤ 2 := by
  unfold project
  split <;> simp

private theorem emitAt_length (k src b free : Nat) (p : Code) :
    (emitAt k src b free p).length ≤ 24 * Machine.nodeCount p + (moveTuple src b).length := by
  induction p generalizing src b free with
  | prim op =>
    have := prim_length src b op
    simp only [emitAt, Machine.nodeCount]
    omega
  | seq p q ih jh =>
    rw [emitAt,Machine.nodeCount]
    cases projection? (.seq p q) with
    | some j => exact Nat.le_trans (project_length k src b j) (by omega)
    | none =>
      simp only
      split
      · have := jh src b free
        omega
      · rw [List.length_append]
        have := ih src b free
        have next := jh b b free
        simp [moveTuple] at next
        omega
  | fan p q ih jh =>
    rw [emitAt, Machine.nodeCount]
    cases literal? q with
    | some v =>
      have := ih src b free
      rw [List.length_append, show (pushWord b v).length = 3 from rfl]
      omega
    | none =>
      simp only [pairAt, List.length_append, join_length]
      have := move_length src free
      have := ih src b (above k free)
      have := jh src free (above k free)
      omega
  | cond g p q gh ih jh =>
    simp only [emitAt, branch, select, List.length_append, List.length_cons, Machine.nodeCount]
    have := move_length src b
    have := move_length src free
    have := gh src free (above k free)
    have := ih src b free
    have := jh src b free
    omega
  | loop p ih =>
    simp only [emitAt, repeatBlock, List.length_append, List.length_cons, drop_length,
      Machine.nodeCount]
    have step := ih b b free
    simp [moveTuple] at step
    omega

/-- The number of instructions before appending the final halt. -/
theorem emit_length (k b : Nat) (p : Code) :
    (emit k b p).length ≤ 24 * Machine.nodeCount p := by
  simpa [emit,moveTuple] using emitAt_length k b b (above k b) p

theorem regions_le (p : Code) : regions p ≤ Machine.depth p + 1 := by
  apply Nat.succ_le_succ
  induction p <;> simp only [temps, Machine.depth] <;> first | omega | split <;> omega

theorem cells_le (k : Nat) (p : Code) :
    cells k p ≤ (Machine.depth p + 1) * (k + 1) :=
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

private theorem move_direct (ha : lo ≤ a) (hb : lo ≤ b) (ua : a < hi) (ub : b < hi) :
    DirectIn lo hi (moveTuple a b) := by
  unfold moveTuple
  split
  · simp [DirectIn]
  · exact clone_direct ha hb ua ub

private theorem drop_direct {j : Nat} (ha : lo ≤ a) (hb : lo ≤ b) (ua : a < hi) (ub : b < hi) :
    DirectIn lo hi (dropBlock a b j) := by
  simp [DirectIn, dropBlock, Forward.code, Instr.direct, Arg.direct, Dest.direct, ha, hb, ua, ub]

private theorem prim_direct (op : Prim) (ha : lo ≤ a) (hb : lo ≤ b)
    (ua : a + 2 < hi) (ub : b + 2 < hi) : DirectIn lo hi (prim a b op) := by
  cases op with
  | id => exact move_direct ha hb (by omega) (by omega)
  | drop => exact drop_direct ha hb (by omega) (by omega)
  | take =>
    exact direct_append.mpr ⟨move_direct ha hb (by omega) (by omega),
      by simp [DirectIn,Instr.direct,Arg.direct,Dest.direct]; omega⟩
  | _ =>
    simp [DirectIn, prim, binary, operands, Instr.direct, Arg.direct, Dest.direct] <;> omega

private theorem project_direct {j : Nat} (ha : lo ≤ a) (hb : lo ≤ b)
    (ua : a+k < hi) (ub : b+k < hi) : DirectIn lo hi (project k a b j) := by
  unfold project
  split <;> simp [DirectIn, Instr.direct, Arg.direct, Dest.direct] <;> omega

private theorem child {p q : Code} (h : b + temps p * (k + 1) ≤ hi) (offset : Nat)
    (start : a = b + offset * (k + 1)) (enough : offset + temps q ≤ temps p) :
    a + temps q * (k + 1) ≤ hi := by
  rw [start, Nat.add_assoc, ← Nat.add_mul]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ enough) _) h

private theorem emit_direct {src free : Nat} (hk : 2 ≤ k) (p : Code)
    (lower : lo ≤ src) (order : src ≤ b) (gap : b+k < free)
    (upper : free + temps p * (k+1) ≤ hi) : DirectIn lo hi (emitAt k src b free p) := by
  induction p generalizing src b free with
  | prim op => exact prim_direct op lower (by omega) (by omega) (by omega)
  | seq p q ih jh =>
    rw [emitAt]
    cases projection? (.seq p q) with
    | some j => exact project_direct lower (by omega) (by omega) (by omega)
    | none =>
      have right : free + temps q * (k+1) ≤ hi :=
        child upper 0 (by simp) (by rw [temps]; omega)
      simp only
      split
      · exact jh lower order gap right
      · exact direct_append.mpr
          ⟨ih lower order gap (child upper 0 (by simp) (by rw [temps]; omega)),
            jh (by omega) (Nat.le_refl b) gap right⟩
  | fan p q ih jh =>
    rw [emitAt]
    cases lit : literal? q with
    | some v =>
      simp only [temps,lit] at upper
      exact direct_append.mpr ⟨ih lower order gap upper,
        by simp [DirectIn,pushWord,Instr.direct,Arg.direct,Dest.direct]; omega⟩
    | none =>
      have left : above k free + temps p * (k+1) ≤ hi :=
        child upper 1 (by simp [above]) (by simp only [temps,lit]; omega)
      have right : above k free + temps q * (k+1) ≤ hi :=
        child upper 1 (by simp [above]) (by simp only [temps,lit]; omega)
      have more : free+k < above k free := Nat.lt_succ_self _
      simp only [pairAt, direct_append]
      exact ⟨jh lower (by omega) more right, ih lower order (by omega) left,
        join_direct (by omega) (by omega) (by omega) (by omega)⟩
  | cond g p q gh ih jh =>
    have test : above k free + temps g * (k+1) ≤ hi :=
      child upper 1 (by simp [above]) (by rw [temps]; omega)
    have more : free+k < above k free := Nat.lt_succ_self _
    simp only [emitAt, branch, select, direct_append, direct_cons]
    exact ⟨gh lower (by omega) more test, by simp [Instr.direct, Arg.direct]; omega,
      ih lower order gap (child upper 0 (by simp) (by rw [temps]; omega)),
      by simp [Instr.direct, Arg.direct],
      jh lower order gap (child upper 0 (by simp) (by rw [temps]; omega))⟩
  | loop p ih =>
    simp only [emitAt, repeatBlock, direct_append, direct_cons]
    have lb : lo ≤ b := by omega
    have drop : DirectIn lo hi (dropBlock b b 1) := drop_direct lb lb (by omega) (by omega)
    exact ⟨move_direct lower lb (by omega) (by omega), ih lb (Nat.le_refl b) gap upper,
      by simp [Instr.direct, Arg.direct]; omega, drop, by simp [Instr.direct], drop⟩

/-- Every direct reference in the emitted program stays in its assigned
bank. Two payload cells suffice for the two statically coded operand loads,
whether or not their guards enable them on a particular run. -/
theorem emit_addresses (hk : 2 ≤ k) (b : Nat) (p : Code) :
    ∀ op ∈ emit k b p, ∀ i ∈ op.direct, b ≤ i ∧ i < b + cells k p := by
  apply emit_direct (free := above k b) hk p (Nat.le_refl _) (Nat.le_refl b) (Nat.lt_succ_self _)
  rw [above, cells, regions, Nat.add_mul, Nat.one_mul]
  omega

end Leftmost.RAM.VM

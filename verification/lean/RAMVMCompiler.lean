import RAMVMControl

/-!
# Simulation of all tuple programs by the register machine

The induction follows the actual evaluation. Its time measure charges
each copy by the tuple capacity. Both calls in a sequence use the same
region. The memory hypothesis on a back edge is exactly the hypothesis
used on the first pass.
-/

namespace Leftmost.RAM.VM

private theorem max_mul (a b c : Nat) : max a b * c = max (a*c) (b*c) := by
  rcases Nat.le_total a b with h | h
  · rw [Nat.max_eq_right h,Nat.max_eq_right (Nat.mul_le_mul_right _ h)]
  · rw [Nat.max_eq_left h,Nat.max_eq_left (Nat.mul_le_mul_right _ h)]

variable {k d b t : Nat} {w : Nat → Nat} {e : Env}
  {xs ys : List Nat} {p : Code}

theorem simulate (hs : Machine.Agree e.same w e.n) (hd : Fits e.n e.k d)
    (hk : k ≤ e.k) (ev : Eval w e.n k p xs ys t) (avail : b + cells k p ≤ d) :
    Block e d b (emit k b p) xs ys (factor k * t) := by
  induction ev generalizing b with
  | prim x y =>
    rw [emit,Nat.mul_one]
    exact prim_run hs hd hk (room avail) x y
  | seq _ _ l r =>
    rw [emit,Nat.mul_succ,Nat.mul_add]
    simp only [cells,regions,max_mul] at avail
    apply Block.mono (Block.seq (l (by unfold cells; omega)) (r (by unfold cells; omega)))
    omega
  | @fan p q x y z t u left right out l r =>
    rw [emit,Nat.mul_succ,Nat.mul_add]
    simp only [cells,regions,max_mul,Nat.add_mul,Nat.one_mul] at avail
    have a : above k b + cells k p ≤ d := by unfold above cells; omega
    have c : above k (above k b) + cells k q ≤ d := by unfold above cells; omega
    intro pc s here input
    exact pair_run hd (room c) left.bounds.1.1 out.1 (l a) (r c) here input
  | @yes g p q x y t u guard _ test part =>
    rw [emit,Nat.mul_succ,Nat.mul_add]
    simp only [cells,regions,max_mul,Nat.add_mul,Nat.one_mul] at avail
    have a : above k b + cells k g ≤ d := by unfold above cells; omega
    apply branch_run hd (room a) guard.bounds.2.1 guard.bounds.1.1 (test a)
    exact part (by unfold cells; omega)
  | @no g p q x y t u guard _ test part =>
    rw [emit,Nat.mul_succ,Nat.mul_add]
    simp only [cells,regions,max_mul,Nat.add_mul,Nat.one_mul] at avail
    have a : above k b + cells k g ≤ d := by unfold above cells; omega
    apply branch_run hd (room a) guard.bounds.2.1 guard.bounds.1.1 (test a)
    exact part (by unfold cells; omega)
  | stop step body =>
    rw [emit,Nat.mul_succ]
    exact stop_run hd (room avail) step.bounds.2.1 (body avail)
  | next step _ body again =>
    rw [emit,Nat.mul_succ,Nat.mul_add]
    exact more_run hd (room avail) step.bounds.2.1 (body avail) (again avail)

/-- The only instruction following the compiled block is a halt. -/
def assemble (k : Nat) (p : Code) : ROM := (emit k 0 p ++ [Instr.halt]).toArray

theorem placed (same : Nat → Nat → Bool) (n scale k : Nat) (p : Code) :
    At ⟨same,n,scale,assemble k p⟩ 0 (emit k 0 p) := by
  intro j hj
  simp [assemble,List.getElem?_append_left hj,List.getElem?_eq_getElem hj]

theorem stop (k : Nat) (p : Code) :
    (assemble k p)[(emit k 0 p).length]? = some .halt := by simp [assemble]

/-- Load the initial tuple into the first block. Unused cells are zero. -/
def initial (d : Nat) (xs : List Nat) : File d :=
  {mem := Vector.ofFn (fun j => ((xs.length::xs)[j.val]?).getD 0)}

theorem initial_tuple (h : xs.length < d) : Tuple (initial d xs).mem 0 xs := by
  refine ⟨?_,?_⟩
  · simp [read,initial,show 0 < d by omega]
  · intro j hj
    rw [Nat.zero_add,Nat.add_comm 1]
    simp [read,initial,show j+1 < d by omega,List.getElem?_eq_getElem hj]

end Leftmost.RAM.VM

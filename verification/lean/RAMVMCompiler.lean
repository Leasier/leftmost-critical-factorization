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

private theorem literal_eq {v : Nat} (h : literal? p = some v) : p = .prim (.lit v) := by
  unfold literal? at h
  split at h <;> simp_all

theorem simulateAt {src free : Nat} (hs : Machine.Agree e.same w e.n) (hd : Fits e.n e.k d)
    (hk : k ≤ e.k) (ev : Eval w e.n k p xs ys t)
    (whereTo : src = b ∨ src+k < b) (low : b+k < free)
    (avail : free + temps p * (k+1) ≤ d) :
    Block e d k src b free (emitAt k src b free p) xs ys (factor k * t) := by
  induction ev generalizing src b free with
  | prim x y =>
    rw [emitAt,Nat.mul_one]
    exact prim_run hs hd hk whereTo (by omega) x y
  | @seq p q x y z t u left right l r =>
    rw [emitAt,Nat.mul_succ,Nat.mul_add]
    simp only [temps,max_mul] at avail
    cases pick : projection? (.seq p q) with
    | some j =>
      intro pc s here input
      obtain ⟨f,steps,out,safe⟩ :=
        project_run hd (by omega) (by omega) left.bounds.1.1 here input
      rw [projection_eval (.seq left right) pick]
      exact ⟨f,steps.mono (by unfold factor; omega),out,fun i hi => safe i (by omega)⟩
    | none =>
      simp only
      split
      · subst p
        cases left
        exact Block.mono (r whereTo low (by omega)) (by omega)
      · apply Block.mono (Block.seq (l whereTo low (by omega)) (r (.inl rfl) low (by omega)))
        omega
  | @fan p q x y z t u left right out l r =>
    rw [emitAt,Nat.mul_succ,Nat.mul_add]
    cases lit : literal? q with
    | some v =>
      have eq : z = [v] := by
        have qp := literal_eq lit
        subst q
        cases right
        rfl
      subst z
      simp only [temps,lit] at avail
      apply Block.mono (Block.seq (l whereTo low avail) (pushWord_run hd (by omega) out.1))
      unfold factor
      omega
    | none =>
      simp only [temps,lit,max_mul,Nat.add_mul,Nat.one_mul] at avail
      have a : above k free + temps p * (k+1) ≤ d := by unfold above; omega
      have c : above k free + temps q * (k+1) ≤ d := by unfold above; omega
      have more : free+k < above k free := Nat.lt_succ_self _
      intro pc s here input
      exact pair_run hd (by omega) low (by omega) left.bounds.1.1 out.1
        (l whereTo (by omega) a) (r (.inr (by omega)) more c) here input
  | @yes g p q x y t u guard _ test part =>
    rw [emitAt,Nat.mul_succ,Nat.mul_add]
    simp only [temps,max_mul,Nat.add_mul,Nat.one_mul] at avail
    have a : above k free + temps g * (k+1) ≤ d := by unfold above; omega
    apply branch_run (by omega) low (by omega) guard.bounds.2.1 guard.bounds.1.1
      (test (.inr (by omega)) (Nat.lt_succ_self _) a)
    exact part whereTo low (by omega)
  | @no g p q x y t u guard _ test part =>
    rw [emitAt,Nat.mul_succ,Nat.mul_add]
    simp only [temps,max_mul,Nat.add_mul,Nat.one_mul] at avail
    have a : above k free + temps g * (k+1) ≤ d := by unfold above; omega
    apply branch_run (by omega) low (by omega) guard.bounds.2.1 guard.bounds.1.1
      (test (.inr (by omega)) (Nat.lt_succ_self _) a)
    exact part whereTo low (by omega)
  | stop step body =>
    rw [emitAt,Nat.mul_succ]
    apply Block.mono (Block.seq (moveTuple_run hd whereTo (by omega) step.bounds.1.1)
      (stop_run hd (by omega) step.bounds.2.1 (body (.inl rfl) low avail)))
    unfold factor
    omega
  | next step _ body again =>
    rw [emitAt,Nat.mul_succ,Nat.mul_add]
    have back := @again b b free (.inl rfl) low avail
    simp only [emitAt,moveTuple] at back
    apply Block.mono (Block.seq (moveTuple_run hd whereTo (by omega) step.bounds.1.1)
      (more_run hd (by omega) step.bounds.2.1 (body (.inl rfl) low avail) back))
    unfold factor
    omega

theorem simulate (hs : Machine.Agree e.same w e.n) (hd : Fits e.n e.k d)
    (hk : k ≤ e.k) (ev : Eval w e.n k p xs ys t) (avail : b + cells k p ≤ d) :
    Block e d k b b (above k b) (emit k b p) xs ys (factor k * t) := by
  apply simulateAt (free := above k b) hs hd hk ev (.inl rfl) (Nat.lt_succ_self _)
  unfold above
  rw [cells,regions,Nat.add_mul,Nat.one_mul] at avail
  omega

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

import RAMMachineMoves

/-!
# Simulation of first-order evaluation by deterministic individual steps

A suspended computation owns a bounded stack of frames. In the induction
hypothesis `r.length + depth p ≤ depth root` reserves enough room for all
calls of the current subprogram. A loop pops its frame on either exit,
so even repeated back edges preserve this invariant.
-/

namespace Leftmost.RAM.Machine

variable {C : Config} {p q : Code} {r : List Frame}
variable {w : Nat → Nat} {x y : List Nat} {t : Nat}

/-- Static inclusion of a subprogram and all of its potential callees. -/
structure Inside (C : Config) (p : Code) : Prop where
  table : ∀ q ∈ labels p, Label C q
  count : counter p ≤ counter C.root

theorem Inside.here (h : Inside C p) : Label C p :=
  h.table p (by cases p <;> simp [labels])

theorem Inside.child (h : Inside C p) (lim : counter q ≤ counter p)
    (inc : ∀ a ∈ labels q, a ∈ labels p) : Inside C q :=
  ⟨fun a m => h.table a (inc a m), Nat.le_trans lim h.count⟩

theorem Stack.push {f : Frame} (s : Stack C r) (room : r.length < depth C.root)
    (ok : Frame.Valid C f) : Stack C (f::r) := by
  refine ⟨room, ?_⟩
  intro g hg
  rcases List.mem_cons.mp hg with eq | m
  · exact eq ▸ ok
  · exact s.2 _ m

theorem Stack.call (s : Stack C r) (room : r.length < depth C.root) (l : Label C p)
    (h : Bound C.n C.k x) : Stack C (.call p x :: r) :=
  s.push room ⟨l, h⟩

private theorem safe_copies (s : Stack C r) (l : Label C p) (h : Bound C.n C.k x) :
    Safe C ⟨.drain (some p), [], x, x, r⟩ := ⟨l, empty_bound, h, h, s⟩

/-- The bound does not depend on the caller or on any loop trip count.
Every occurrence of `Eval` is eliminated by induction. Only `next` is
used to describe the resulting execution. -/
theorem simulate (hs : Agree C.same w C.n) (h : Eval w C.n C.k p x y t) :
    ∀ {r}, Stack C r → Inside C p → r.length + depth p ≤ depth C.root →
      Runs C (start p x r) (finish y r) (factor C.k * t) := by
  induction h with
  | prim hx hy =>
    intro r s here _
    rw [Nat.mul_one]
    exact prim_moves hs s here.here here.count hx hy
  | @seq p q x y z t u left right ih jh =>
    intro r s here room
    rw [depth] at room
    have s₁ := s.call (by omega) here.here empty_bound
    have a := ih s₁ (here.child (by rw [counter]; omega)
      (fun _ m => by simp [labels, m])) (by rw [List.length_cons]; omega)
    have b := jh s (here.child (by rw [counter]; omega)
      (fun _ m => by simp [labels, m])) (by omega)
    have first := a.pre (safe_start s here.here left.bounds.1) rfl
    have last := b.pre (safe_finish s₁ left.bounds.2) rfl
    apply (first.trans last).mono
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    unfold factor
    omega
  | @fan p q x y z t u left right out ih jh =>
    intro r s here room
    rw [depth] at room
    obtain ⟨hx, hy⟩ := left.bounds
    have s₁ := s.call (by omega) here.here hx
    have s₂ : Stack C (.join y :: r) := s.push (by omega) hy
    have a := ih s₁ (here.child (by rw [counter]; omega)
      (fun _ m => by simp [labels, m])) (by rw [List.length_cons]; omega)
    have b := jh s₂ (here.child (by rw [counter]; omega)
      (fun _ m => by simp [labels, m])) (by rw [List.length_cons]; omega)
    have save := (copy_moves s here.here hx).pre (safe_start s here.here hx) rfl
    have first := a.pre (safe_copies s here.here hx) rfl
    have last := b.pre (safe_finish s₁ hy) rfl
    have join := (join_moves s out).pre (safe_finish s₂ right.bounds.2) rfl
    apply (((save.trans first).trans last).trans join).mono
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    unfold factor
    have := hx.1
    have := hy.1
    omega
  | @yes g p q x y t u guard part ih jh
  | @no g p q x y t u guard part ih jh =>
    intro r s here room
    rw [depth] at room
    obtain ⟨hx, ht⟩ := guard.bounds
    have s₁ := s.call (by omega) here.here hx
    have a := ih s₁ (here.child (by rw [counter]; omega)
      (fun _ m => by simp [labels, m])) (by rw [List.length_cons]; omega)
    have b := jh s (here.child (by rw [counter]; omega)
      (fun _ m => by simp [labels, m])) (by omega)
    have save := (copy_moves s here.here hx).pre (safe_start s here.here hx) rfl
    have test := a.pre (safe_copies s here.here hx) rfl
    have take := b.pre (safe_finish s₁ ht) rfl
    apply ((save.trans test).trans take).mono
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    unfold factor
    have := hx.1
    omega
  | @stop body x y t step ih =>
    intro r s here room
    rw [depth] at room
    obtain ⟨hx, hy⟩ := step.bounds
    have s₁ := s.call (by omega) here.here empty_bound
    have a := ih s₁ (here.child (by rw [counter]; omega)
      (fun _ m => by simp [labels, m])) (by rw [List.length_cons]; omega)
    have enter := a.pre (safe_start s here.here hx) rfl
    have leave := Runs.one (safe_finish s₁ hy) rfl (safe_finish s hy.tail)
    apply (enter.trans leave).mono
    rw [Nat.mul_add, Nat.mul_one]
    unfold factor
    omega
  | @next body x y z t u step rest ih jh =>
    intro r s here room
    have b := jh s here room
    rw [depth] at room
    obtain ⟨hx, hy⟩ := step.bounds
    have s₁ := s.call (by omega) here.here empty_bound
    have a := ih s₁ (here.child (by rw [counter]; omega)
      (fun _ m => by simp [labels, m])) (by rw [List.length_cons]; omega)
    have enter := a.pre (safe_start s here.here hx) rfl
    have again := b.pre (safe_finish s₁ hy) rfl
    apply (enter.trans again).mono
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    unfold factor
    omega

end Leftmost.RAM.Machine

import RAMRecord

/-!
# Detecting changed grid levels

After each unequal pair of coordinates, division by two moves to
the next level. Equal coordinates stop the loop immediately, so the
time bound depends on the number of changes, even with a large limit.
-/

namespace Leftmost.RAM

open Amortized

namespace Grid

structure Cursor where
  x : Nat
  y : Nat
  left : Nat
  seen : Nat

def args (s : Cursor) := [s.x,s.y,s.left,s.seen]
def pre (k : Nat) (a : Tape) (s : Cursor) :=
  Fits a.n k s.x ∧ Fits a.n k s.y ∧ Fits a.n k (s.left+s.seen)
def out (_ : Tape) (s : Cursor) := [changes s.x s.y s.left + s.seen]
def pot (_ : Tape) (s : Cursor) := changes s.x s.y s.left
def fee (_ : Tape) (_ : Cursor) := 0

def step (_ : Tape) (s : Cursor) : Sum (List Nat) Cursor :=
  if s.left = 0 ∨ s.x = s.y then .inl [s.seen]
  else .inr ⟨s.x/2,s.y/2,s.left-1,s.seen+1⟩

def bounded (k : Nat) : {j : Nat // ∀ a s, pre k a s → Bound a.n j (args s)} := by
  refine ⟨max k 4, fun _ _ h => ⟨Nat.le_max_right _ _,?_⟩⟩
  intro z hz
  apply Fits.mono _ (Nat.le_max_left k 4)
  simp [args] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2.down (Nat.le_add_right _ _)
  · exact h.2.2.down (Nat.le_add_left _ _)

theorem law (k : Nat) : Law (pre k) out pot fee step := by
  rintro a ⟨x,y,_|m,t⟩ h
  · simp [step, out, pot, fee, changes]
  by_cases eq : x = y
  · simp [step, eq, out, pot, fee, changes]
  simp only [step, Nat.succ_ne_zero, eq, or_self, ↓reduceIte, Nat.add_sub_cancel,
    out, pot, fee, changes]
  obtain ⟨hx,hy,ht⟩ := h
  refine ⟨⟨hx.down (Nat.div_le_self _ _),hy.down (Nat.div_le_self _ _),ht.down ?_⟩,?_,?_⟩
  · dsimp only
    omega
  · simp only [List.cons.injEq]
    exact ⟨by omega,trivial⟩
  · omega

def body (k : Nat) : Impl args (pre k) (fun a s => tag args (step a s)) fee := by
  intro j
  let C := context args (pre k) fee j
  have x : Num C (fun i => i.2.x) := Num.reg C 0 (fun _ => rfl)
  have y : Num C (fun i => i.2.y) := Num.reg C 1 (fun _ => rfl)
  have left : Num C (fun i => i.2.left) := Num.reg C 2 (fun _ => rfl)
  have seen : Num C (fun i => i.2.seen) := Num.reg C 3 (fun _ => rfl)
  have zero := Num.lit C 0
  have one := Num.lit C 1
  have two := Num.lit C 2
  have stop := (left.eq zero).or (x.eq y)
  have done := zero.cons seen
  have next := one.cons ((x.div two).cons ((y.div two).cons ((left.sub one).cons (seen.add one))))
  refine Can.congr (Can.ite stop (done.on _) (next.on _)) ?_
  intro i _
  simp only [step]
  split <;> rfl

def impl (k : Nat) : Impl args (pre k) out pot := Impl.loop (bounded k) (law k) (body k)

end Grid

def grid_impl : GridImpl := by
  intro k
  let C := context (fun x : Nat × Nat × Nat => [x.1,x.2.1,x.2.2]) (fun _ _ => True)
    (fun _ x => changes x.1 x.2.1 x.2.2) k
  have input := (Can.input C).append (Num.lit C 0)
  refine (Grid.impl k).call (C := C) (fun i => ⟨i.2.1,i.2.2.1,i.2.2.2,0⟩) input ?_
    (Pay.of_le (fun _ _ => Nat.le_refl _))
  intro i h
  exact ⟨h.2.head,h.2.tail.head,h.2.tail.tail.head⟩

end Leftmost.RAM

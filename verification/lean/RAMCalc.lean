import RAMModel

namespace Leftmost.RAM

/-- The equality pattern of a nonempty input, padded by its first symbol. -/
structure Tape where
  w : Nat → Nat
  n : Nat
  pos : 0 < n
  pad : ∀ i, w (idx n i) = w i

structure Ctx (I : Type) where
  a : I → Tape
  arg : I → List Nat
  ok : I → Prop
  budget : I → Nat
  bound : {k : Nat // ∀ i, ok i → Bound (a i).n k (arg i)}
  count : {m : Nat // ∀ i, ok i → (arg i).length ≤ m} :=
    ⟨bound.1,fun i hi => (bound.2 i hi).1⟩

variable {I X : Type}

def Ctx.on (C : Ctx I) (P : I → Prop) : Ctx I where
  a := C.a
  arg := C.arg
  ok i := C.ok i ∧ P i
  budget := C.budget
  bound := ⟨C.bound.1,fun i hi => C.bound.2 i hi.1⟩
  count := ⟨C.count.1,fun i hi => C.count.2 i hi.1⟩

/-- Keep output width, length and the cost of temporary storage separate.
Reading one field of a long tuple need not inflate all later values. -/
structure Shape (C : Ctx I) (v : I → List Nat) where
  count : Nat
  width : Nat
  check : ∀ i, C.ok i → (v i).length ≤ count ∧ ∀ x ∈ v i, Fits (C.a i).n width x

/-- A program, two static resource constants and its correctness proof.
Only the code is loaded at execution time. -/
structure Can (C : Ctx I) (v : I → List Nat) where
  code : Code
  k : Nat
  ticks : Nat
  result : Shape C v
  run : ∀ i, C.ok i → ∃ t,
    Eval (C.a i).w (C.a i).n k code (C.arg i) (v i) t ∧ t ≤ ticks * (C.budget i + 1)

abbrev Num (C : Ctx I) (f : I → Nat) : Type := Can C (fun i => [f i])
abbrev Test (C : Ctx I) (P : I → Prop) [DecidablePred P] : Type :=
  Num C (fun i => if P i then 1 else 0)

def Small (C : Ctx I) (f : I → Nat) : Type :=
  {k : Nat // ∀ i, C.ok i → Fits (C.a i).n k (f i)}

def Pay (C : Ctx I) (t : I → Nat) : Type :=
  {k : Nat // ∀ i, C.ok i → t i ≤ k * (C.budget i + 1)}

def context (args : X → List Nat) (pre : Tape → X → Prop)
    (cost : Tape → X → Nat) (k : Nat) : Ctx (Tape × X) where
  a i := i.1
  arg i := args i.2
  ok i := pre i.1 i.2 ∧ Bound i.1.n k (args i.2)
  budget i := cost i.1 i.2
  bound := ⟨k, fun _ hi => hi.2⟩

/-- One uniform program for all inputs, given a fixed bound on the
number of input registers and their width as a multiple of the index width. -/
def Impl (args : X → List Nat) (pre : Tape → X → Prop)
    (out : Tape → X → List Nat) (cost : Tape → X → Nat) : Type :=
  ∀ k, Can (context args pre cost k) (fun i => out i.1 i.2)

def tag (args : X → List Nat) : Sum (List Nat) X → List Nat
  | .inl ys => 0 :: ys
  | .inr y => 1 :: args y

def Law (pre : Tape → X → Prop) (out : Tape → X → List Nat)
    (pot fee : Tape → X → Nat) (step : Tape → X → Sum (List Nat) X) : Prop :=
  ∀ a x, pre a x →
    match step a x with
    | .inl ys => ys = out a x ∧ fee a x ≤ pot a x
    | .inr y => pre a y ∧ out a y = out a x ∧ pot a y + fee a x + 1 ≤ pot a x

end Leftmost.RAM

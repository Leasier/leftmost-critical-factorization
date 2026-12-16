/-!
# Finite word programs
The only access to letters is an equality test on two read-only positions.
A program has no arbitrary function arguments. Its registers are finite
tuples of unsigned words. `Eval` is the intermediate semantics used for
composing programs before lowering tuple operations to individual steps.
-/
namespace Leftmost.RAM

def Fits (n k x : Nat) : Prop := x < 2^(k*(n.log2+1))

def Bound (n k : Nat) (xs : List Nat) : Prop :=
  xs.length ≤ k ∧ ∀ x ∈ xs, Fits n k x

inductive Bin where
  | add | sub | mul | div | mod | min | max | eq | lt | le
  | shl | shr | band | sym
  deriving DecidableEq, Repr

def idx (n i : Nat) := if i < n then i else 0

def Bin.run (w : Nat → Nat) (n : Nat) (op : Bin) (a b : Nat) : Nat :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .div => a / b
  | .mod => a % b
  | .min => Min.min a b
  | .max => Max.max a b
  | .eq => if a = b then 1 else 0
  | .lt => if a < b then 1 else 0
  | .le => if a ≤ b then 1 else 0
  | .shl => a <<< b
  | .shr => a >>> b
  | .band => a &&& b
  | .sym => if w (idx n a) = w (idx n b) then 1 else 0

inductive Prim where
  | id | nil | lit (x : Nat) | take (k : Nat) | drop (k : Nat) | bin (op : Bin)
  deriving DecidableEq, Repr

def Prim.run (w : Nat → Nat) (n : Nat) (op : Prim) (xs : List Nat) : List Nat :=
  match op with
  | .id => xs
  | .nil => []
  | .lit x => [x]
  | .take k => xs.take k
  | .drop k => xs.drop k
  | .bin b => [b.run w n (xs.headD 0) (xs.tail.headD 0)]

inductive Code where
  | prim (op : Prim)
  | seq (p q : Code)
  | fan (p q : Code)
  | cond (g p q : Code)
  | loop (body : Code)
  deriving DecidableEq, Repr

inductive Eval (w : Nat → Nat) (n k : Nat) : Code → List Nat → List Nat → Nat → Prop
  | prim {op : Prim} {x} (inb : Bound n k x) (outb : Bound n k (op.run w n x)) :
      Eval w n k (.prim op) x (op.run w n x) 1
  | seq {p q x y z t u} (left : Eval w n k p x y t) (right : Eval w n k q y z u) :
      Eval w n k (.seq p q) x z (t+u+1)
  | fan {p q x y z t u} (left : Eval w n k p x y t) (right : Eval w n k q x z u)
      (outb : Bound n k (y++z)) : Eval w n k (.fan p q) x (y++z) (t+u+1)
  | yes {g p q x y t u} (guard : Eval w n k g x [1] t) (part : Eval w n k p x y u) :
      Eval w n k (.cond g p q) x y (t+u+1)
  | no {g p q x y t u} (guard : Eval w n k g x [0] t) (part : Eval w n k q x y u) :
      Eval w n k (.cond g p q) x y (t+u+1)
  | stop {body x y t} (step : Eval w n k body x (0::y) t) :
      Eval w n k (.loop body) x y (t+1)
  | next {body x y z t u} (step : Eval w n k body x (1::y) t)
      (rest : Eval w n k (.loop body) y z u) : Eval w n k (.loop body) x z (t+u+1)

variable {w : Nat → Nat} {n k l x : Nat} {p : Code} {a b : List Nat} {t : Nat}

theorem Fits.mono (h : Fits n k x) (le : k ≤ l) : Fits n l x :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ le))

theorem Bound.mono (h : Bound n k a) (le : k ≤ l) : Bound n l a :=
  ⟨Nat.le_trans h.1 le, fun _ m => (h.2 _ m).mono le⟩

theorem Bound.tail (h : Bound n k (x::a)) : Bound n k a :=
  ⟨Nat.le_trans (Nat.le_succ _) h.1, fun _ m => h.2 _ (.tail _ m)⟩

theorem Eval.bounds (h : Eval w n k p a b t) : Bound n k a ∧ Bound n k b := by
  induction h with
  | prim i o => exact ⟨i,o⟩
  | seq _ _ i j | next _ _ i j => exact ⟨i.1,j.2⟩
  | yes _ _ _ j | no _ _ _ j => exact j
  | fan _ _ o i _ => exact ⟨i.1,o⟩
  | stop _ i => exact ⟨i.1,i.2.tail⟩

theorem Eval.mono (h : Eval w n k p a b t) (le : k ≤ l) : Eval w n l p a b t := by
  induction h with
  | prim i o => exact .prim (i.mono le) (o.mono le)
  | seq _ _ i j => exact .seq i j
  | fan _ _ o i j => exact .fan i j (o.mono le)
  | yes _ _ i j => exact .yes i j
  | no _ _ i j => exact .no i j
  | stop _ i => exact .stop i
  | next _ _ i j => exact .next i j

end Leftmost.RAM

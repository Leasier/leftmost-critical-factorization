import RAMModel

/-!
# Small-step stack machine for first-order word programs

The machine has three data-stack heads, a return-stack head and a program
counter. The payload of a frame is a saved stack head. Transferring a head
moves ownership of its list of cells. No step copies the tail of a list.
`reverse` and `drain` move one cell at a time, in particular when saving a
second copy of an argument or concatenating results.

A `Code` in the control state denotes a label in the fixed input program.
The static table and its size bound below are used only in certificates.
They are never traversed by the machine.
-/

namespace Leftmost.RAM.Machine

/-- A call saves its parent label and, in branching expressions, a
private copy of the argument. A join saves the left result. -/
inductive Frame
  | call (parent : Code) (saved : List Nat)
  | join (left : List Nat)

/-- `reverse` transfers the first stack to the second stack in reverse.
`drain` consumes the reversed stack, pushing to the second and, if a
parent is present, to the third stack too. -/
inductive PC
  | enter (p : Code)
  | ret
  | reverse (parent : Option Code)
  | drain (parent : Option Code)
  | pick (remaining : Nat)
  | skip (remaining : Nat)
  | clear

structure State where
  pc : PC
  a : List Nat
  b : List Nat
  c : List Nat
  stack : List Frame

def start (p : Code) (x : List Nat) (r : List Frame := []) : State :=
  ⟨.enter p, x, [], [], r⟩

def finish (y : List Nat) (r : List Frame := []) : State :=
  ⟨.ret, y, [], [], r⟩

/-- The read-only interface may represent letters of any type. -/
def Agree (same : Nat → Nat → Bool) (w : Nat → Nat) (n : Nat) : Prop :=
  ∀ i j, i < n → j < n → (same i j = true ↔ w i = w j)

/-- Unsigned register write. `width` is the machine word size.
Taking the residue specifies truncation to the low bits. -/
def word (width x : Nat) : Nat := x % 2^width

/- Avoid allocating an explicit power of two to simulate a register
write when the value already fits. This optimization of the Lean test
interpreter preserves the hardware truncation equation above. -/
private def truncateWord (width x : Nat) : Nat :=
  if x.log2 < width then x else x % 2^width

@[csimp] theorem word_fast : @word = @truncateWord := by
  funext width x
  unfold word truncateWord
  split
  · rename_i h
    by_cases hx : x = 0
    · simp [hx]
    exact Nat.mod_eq_of_lt ((Nat.log2_lt hx).mp h)
  · rfl

/-- ALU semantics. Subtraction saturates, division by zero returns zero,
and remainder by zero returns the dividend. Oversized left shifts never
construct a large intermediate. The empty input needs no letter read. -/
def alu (same : Nat → Nat → Bool) (n width : Nat) (op : Bin) (a b : Nat) : Nat :=
  word width (match op with
    | .add => a + b
    | .sub => a - b
    | .mul => a * b
    | .div => a / b
    | .mod => a % b
    | .min => min a b
    | .max => max a b
    | .eq => if a = b then 1 else 0
    | .lt => if a < b then 1 else 0
    | .le => if a ≤ b then 1 else 0
    | .shl => if b < width then a <<< b else 0
    | .shr => a >>> b
    | .band => a &&& b
    | .sym => if n = 0 then 1 else if same (idx n a) (idx n b) then 1 else 0)

/-- One deterministic machine instruction. `none` marks a halted state
or an invalid control transfer. The simulation ends in `finish y []`.
The only input access is the alphabet-equality instruction of `alu`. -/
def next (same : Nat → Nat → Bool) (n width : Nat) : State → Option State
  | ⟨.enter (.prim .id), x, [], [], r⟩ => some (finish x r)
  | ⟨.enter (.prim .nil), x, [], [], r⟩ => some ⟨.clear, x, [], [], r⟩
  | ⟨.enter (.prim (.lit a)), x, [], [], r⟩ => some ⟨.clear, x, [word width a], [], r⟩
  | ⟨.enter (.prim (.bin op)), x, [], [], r⟩ =>
    some ⟨.clear, x, [alu same n width op (x.headD 0) (x.tail.headD 0)], [], r⟩
  | ⟨.enter (.prim (.take j)), x, [], [], r⟩ => some ⟨.pick j, x, [], [], r⟩
  | ⟨.enter (.prim (.drop j)), x, [], [], r⟩ => some ⟨.skip j, x, [], [], r⟩
  | ⟨.enter (.seq p q), x, [], [], r⟩ => some (start p x (.call (.seq p q) [] :: r))
  | ⟨.enter (.fan p q), x, [], [], r⟩ => some ⟨.reverse (some (.fan p q)), x, [], [], r⟩
  | ⟨.enter (.cond g p q), x, [], [], r⟩ => some ⟨.reverse (some (.cond g p q)), x, [], [], r⟩
  | ⟨.enter (.loop p), x, [], [], r⟩ => some (start p x (.call (.loop p) [] :: r))
  | ⟨.ret, y, [], [], .call (.seq _ q) [] :: r⟩ => some (start q y r)
  | ⟨.ret, y, [], [], .call (.fan _ q) x :: r⟩ => some (start q x (.join y :: r))
  | ⟨.ret, [1], [], [], .call (.cond _ p _) x :: r⟩ => some (start p x r)
  | ⟨.ret, [0], [], [], .call (.cond _ _ q) x :: r⟩ => some (start q x r)
  | ⟨.ret, 0 :: y, [], [], .call (.loop _) [] :: r⟩ => some (finish y r)
  | ⟨.ret, 1 :: y, [], [], .call (.loop p) [] :: r⟩ => some (start (.loop p) y r)
  | ⟨.ret, z, [], [], .join y :: r⟩ => some ⟨.reverse none, y, [], z, r⟩
  | ⟨.reverse o, a :: x, y, z, r⟩ => some ⟨.reverse o, x, a :: y, z, r⟩
  | ⟨.reverse o, [], y, z, r⟩ => some ⟨.drain o, y, z, [], r⟩
  | ⟨.drain none, a :: x, y, [], r⟩ => some ⟨.drain none, x, a :: y, [], r⟩
  | ⟨.drain none, [], y, [], r⟩ => some (finish y r)
  | ⟨.drain (some p), a :: x, y, z, r⟩ => some ⟨.drain (some p), x, a :: y, a :: z, r⟩
  | ⟨.drain (some (.fan p q)), [], y, z, r⟩ =>
    some (start p y (.call (.fan p q) z :: r))
  | ⟨.drain (some (.cond g p q)), [], y, z, r⟩ =>
    some (start g y (.call (.cond g p q) z :: r))
  | ⟨.pick 0, x, y, [], r⟩ => some ⟨.clear, x, y, [], r⟩
  | ⟨.pick (_ + 1), [], y, [], r⟩ => some ⟨.clear, [], y, [], r⟩
  | ⟨.pick (j + 1), a :: x, y, [], r⟩ => some ⟨.pick j, x, a :: y, [], r⟩
  | ⟨.skip 0, x, [], [], r⟩ => some (finish x r)
  | ⟨.skip (_ + 1), [], [], [], r⟩ => some (finish [] r)
  | ⟨.skip (j + 1), _ :: x, [], [], r⟩ => some ⟨.skip j, x, [], [], r⟩
  | ⟨.clear, _ :: x, y, [], r⟩ => some ⟨.clear, x, y, [], r⟩
  | ⟨.clear, [], y, [], r⟩ => some ⟨.drain none, y, [], [], r⟩
  | _ => none

/-- The static table of control labels, including all continuations. -/
def labels : Code → List Code
  | .prim a => [.prim a]
  | .seq p q => .seq p q :: (labels p ++ labels q)
  | .fan p q => .fan p q :: (labels p ++ labels q)
  | .cond g p q => .cond g p q :: (labels g ++ labels p ++ labels q)
  | .loop p => .loop p :: labels p

/-- A loop retains one frame for the current body. Its back edge pops
that frame before entering the loop again. -/
def depth : Code → Nat
  | .prim _ => 0
  | .seq p q | .fan p q => max (depth p) (depth q) + 1
  | .cond g p q => max (depth g) (max (depth p) (depth q)) + 1
  | .loop p => depth p + 1

/-- Maximum literal or initial transfer count in the static code. -/
def counter : Code → Nat
  | .prim (.lit i) | .prim (.take i) | .prim (.drop i) => i
  | .prim _ => 0
  | .seq p q | .fan p q => max (counter p) (counter q)
  | .cond g p q => max (counter g) (max (counter p) (counter q))
  | .loop p => counter p

/-- The immutable environment. `next` uses only the equality oracle,
length and machine word size. -/
structure Config where
  same : Nat → Nat → Bool
  n : Nat
  k : Nat
  root : Code

def Config.width (C : Config) : Nat := C.k * (C.n.log2 + 1)

def Config.step (C : Config) : State → Option State := next C.same C.n C.width

def Label (C : Config) (p : Code) : Prop := p ∈ labels C.root

def PC.Valid (C : Config) : PC → Prop
  | .enter p | .reverse (some p) | .drain (some p) => Label C p
  | .pick j | .skip j => j ≤ counter C.root
  | _ => True

def Frame.Valid (C : Config) : Frame → Prop
  | .call p x => Label C p ∧ Bound C.n C.k x
  | .join x => Bound C.n C.k x

def Stack (C : Config) (r : List Frame) : Prop :=
  r.length ≤ depth C.root ∧ ∀ f ∈ r, Frame.Valid C f

structure Safe (C : Config) (s : State) : Prop where
  pc : PC.Valid C s.pc
  a : Bound C.n C.k s.a
  b : Bound C.n C.k s.b
  c : Bound C.n C.k s.c
  stack : Stack C s.stack

/-- Exactly `t` individual instructions, including safety at both
endpoints and at every intermediate state. -/
inductive Trace (C : Config) : State → State → Nat → Prop
  | done {s} : Safe C s → Trace C s s 0
  | step {s u v t} : Safe C s → C.step s = some u → Trace C u v t →
      Trace C s v (t + 1)

variable {C : Config} {s u v : State} {t h : Nat}

theorem Trace.trans (x : Trace C s u t) (y : Trace C u v h) : Trace C s v (t + h) := by
  induction x with
  | done => simpa using y
  | step a b _ ih => rw [Nat.succ_add]; exact .step a b (ih y)

/-- An upper bound on the number of machine instructions. -/
def Runs (C : Config) (s v : State) (h : Nat) : Prop :=
  ∃ t, t ≤ h ∧ Trace C s v t

theorem Runs.trans (x : Runs C s u t) (y : Runs C u v h) : Runs C s v (t + h) := by
  obtain ⟨i, hi, a⟩ := x
  obtain ⟨j, hj, b⟩ := y
  exact ⟨i+j, Nat.add_le_add hi hj, a.trans b⟩

theorem Runs.mono (x : Runs C s u t) (le : t ≤ h) : Runs C s u h := by
  obtain ⟨i, hi, a⟩ := x
  exact ⟨i, Nat.le_trans hi le, a⟩

theorem Runs.pre (x : Runs C u v t) (a : Safe C s) (b : C.step s = some u) :
    Runs C s v (t+1) := by
  obtain ⟨i, hi, r⟩ := x
  exact ⟨i+1, Nat.succ_le_succ hi, .step a b r⟩

theorem Runs.one (a : Safe C s) (b : C.step s = some v) (c : Safe C v) :
    Runs C s v 1 :=
  ⟨1, Nat.le_refl _, .step a b (.done c)⟩

end Leftmost.RAM.Machine

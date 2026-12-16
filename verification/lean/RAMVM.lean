import RAMMachineMoves

/-!
# A register machine with direct and indirect addressing

The program is an immutable array. Each instruction moves one word,
writes one ALU result, branches, jumps back or halts. Four scratch
registers and a contiguous bank of `d` cells form the writable data
store. The program counter addresses instructions in the array.
-/

namespace Leftmost.RAM.VM

open Machine

abbrev Mem (d : Nat) := Vector Nat d

variable {d : Nat}

def read (m : Mem d) (i : Nat) := m[i]?.getD 0

def write (m : Mem d) (i v : Nat) : Mem d :=
  if h : i < d then m.set i v h else m

@[simp] theorem read_write (m : Mem d) {i : Nat} (hi : i < d) (v : Nat) :
    read (write m i v) i = v := by
  simp [read,write,hi]

theorem read_other (m : Mem d) {i j : Nat} (ne : i ≠ j) (v : Nat) :
    read (write m i v) j = read m j := by
  by_cases h : i < d
  · unfold write read
    rw [dite_eq_left h]
    by_cases g : j < d
    · simp [g,ne]
    · simp [Vector.getElem?_eq_none (Nat.le_of_not_gt g)]
  · simp [write,h]

structure File (d : Nat) where
  mem : Mem d
  i : Nat := 0
  j : Nat := 0
  rem : Nat := 0
  tmp : Nat := 0

inductive Arg where
  | lit (v : Nat)
  | cell (a : Nat)
  | i | j | rem | tmp
  | source
  deriving Repr

inductive Dest where
  | cell (a : Nat)
  | i | j | rem | tmp
  | sink
  deriving Repr

def Arg.get (s : File d) : Arg → Nat
  | .lit v => v
  | .cell a => read s.mem a
  | .i => s.i
  | .j => s.j
  | .rem => s.rem
  | .tmp => s.tmp
  | .source => read s.mem s.i

def Dest.put (s : File d) (v : Nat) : Dest → File d
  | .cell a => {s with mem := write s.mem a v}
  | .i => {s with i := v}
  | .j => {s with j := v}
  | .rem => {s with rem := v}
  | .tmp => {s with tmp := v}
  | .sink => {s with mem := write s.mem s.j v}

inductive Instr where
  | mov (dst : Dest) (x : Arg)
  | calc (dst : Dest) (op : Bin) (x y : Arg)
  | zero (x : Arg) (skip : Nat)
  | back (offset : Nat)
  | halt
  deriving Repr

def Instr.left : Instr → Arg
  | .mov _ x | .calc _ _ x _ | .zero x _ => x
  | _ => .lit 0

def Instr.right : Instr → Arg
  | .calc _ _ _ y => y
  | _ => .lit 0

def Instr.dst : Instr → Option Dest
  | .mov dest _ | .calc dest _ _ _ => some dest
  | _ => none

def Arg.address (s : File d) : Arg → Option Nat
  | .cell a => some a
  | .source => some s.i
  | _ => none

def Dest.address (s : File d) : Dest → Option Nat
  | .cell a => some a
  | .sink => some s.j
  | _ => none

def Instr.reads (s : File d) (op : Instr) : List Nat :=
  (op.left.address s).toList ++ (op.right.address s).toList

def Instr.target (s : File d) (op : Instr) : Option Nat :=
  op.dst.bind (Dest.address s)

/-- Every requested read and write addresses a cell in the allocated bank.
Both direct operands and indirect transfers are covered. -/
def Instr.InBounds (s : File d) (op : Instr) : Prop :=
  (∀ i ∈ op.reads s, i < d) ∧ ∀ i, op.target s = some i → i < d

macro "check_ports" : tactic =>
  `(tactic| (simp [Instr.InBounds,Instr.reads,Instr.target,Instr.left,Instr.right,
    Instr.dst,Arg.address,Dest.address] <;> omega))

abbrev ROM := Array Instr

structure Env where
  same : Nat → Nat → Bool
  n : Nat
  k : Nat
  rom : ROM

def Env.width (e : Env) := e.k * (e.n.log2+1)

def Instr.exec (e : Env) (pc : Nat) (s : File d) : Instr → Option (Nat × File d)
  | .mov dst x => some (pc+1,dst.put s (x.get s))
  | .calc dst op x y => some (pc+1,dst.put s (alu e.same e.n e.width op (x.get s) (y.get s)))
  | .zero x skip => some (if x.get s = 0 then pc+1+skip else pc+1,s)
  | .back offset => some (pc-offset,s)
  | .halt => none

def step (e : Env) (pc : Nat) (s : File d) :=
  e.rom[pc]?.bind (Instr.exec e pc s)

def run (e : Env) : Nat → Nat → File d → Option (Nat × File d)
  | 0, pc, s => some (pc,s)
  | t+1, pc, s => (step e pc s).bind (fun r => run e t r.1 r.2)

/-- Code occupying a contiguous interval of program addresses. -/
def At (e : Env) (pc : Nat) (code : List Instr) : Prop :=
  ∀ j, ∀ hj : j < code.length, e.rom[pc+j]? = some code[j]

variable {e : Env} {pc q r t u v : Nat} {s a b : File d} {p l : List Instr} {op : Instr}

theorem At.left (h : At e pc (p++l)) : At e pc p := by
  intro j hj
  rw [h j (by simp; omega),List.getElem_append_left hj]

theorem At.right (h : At e pc (p++l)) : At e (pc+p.length) l := by
  intro j hj
  rw [Nat.add_assoc,h _ (by simp; omega),List.getElem_append_right (by omega)]
  simp

theorem At.head (h : At e pc (op::p)) : e.rom[pc]? = some op := h 0 (by simp)

theorem At.tail (h : At e pc (op::p)) : At e (pc+1) p := by
  intro j hj
  rw [Nat.add_assoc,Nat.add_comm 1 j,h _ (by simp; omega)]
  rfl

/-- A run in which every actual operand is in bounds. -/
inductive Path (e : Env) : Nat → File d → Nat → File d → Nat → Prop
  | done {pc : Nat} {s : File d} : Path e pc s pc s 0
  | next {pc : Nat} {s : File d} {q : Nat} {a : File d} {r : Nat} {b : File d}
      {t : Nat} {op : Instr} (fetch : e.rom[pc]? = some op) (access : op.InBounds s)
      (act : op.exec e pc s = some (q,a)) (rest : Path e q a r b t) : Path e pc s r b (t+1)

theorem Path.run_eq (h : Path e pc s q a t) : run e t pc s = some (q,a) := by
  induction h with
  | done => rfl
  | next fetch _ act _ ih => simp [run,step,fetch,act,ih]

theorem Path.trans (x : Path e pc s q a t) (y : Path e q a r b u) :
    Path e pc s r b (t+u) := by
  induction x with
  | done => simpa using y
  | next fetch ok act _ ih => rw [Nat.succ_add]; exact .next fetch ok act (ih y)

/-- An upper bound on the number of instructions between two states. -/
def Runs (e : Env) (pc : Nat) (s : File d) (q : Nat) (a : File d) (limit : Nat) :=
  ∃ t, t ≤ limit ∧ Path e pc s q a t

theorem Runs.refl (pc : Nat) (s : File d) : Runs e pc s pc s 0 :=
  ⟨0,Nat.le_refl _,.done⟩

theorem Runs.mono (x : Runs e pc s q a t) (le : t ≤ u) : Runs e pc s q a u := by
  obtain ⟨n,f,h⟩ := x
  exact ⟨n,Nat.le_trans f le,h⟩

theorem Runs.one (h : e.rom[pc]? = some op) (act : op.exec e pc s = some (q,a))
    (access : op.InBounds s := by check_ports) : Runs e pc s q a 1 :=
  ⟨1,Nat.le_refl _,.next h access act .done⟩

theorem Runs.trans (x : Runs e pc s q a t) (y : Runs e q a r b u) :
    Runs e pc s r b (t+u) := by
  obtain ⟨i,f,h⟩ := x
  obtain ⟨j,g,m⟩ := y
  exact ⟨i+j,Nat.add_le_add f g,h.trans m⟩

/-- A length followed by its consecutive words. -/
structure Tuple (m : Mem d) (base : Nat) (xs : List Nat) : Prop where
  length : read m base = xs.length
  data : ∀ j, ∀ hj : j < xs.length, read m (base+1+j) = xs[j]

def Keeps (m n : Mem d) (base : Nat) : Prop := ∀ j, j < base → read n j = read m j

theorem Keeps.trans {m n o : Mem d} {i j : Nat} (x : Keeps m n i) (y : Keeps n o j) :
    Keeps m o (min i j) :=
  fun a ha => (y a (by omega)).trans (x a (by omega))

theorem Keeps.mono {m n : Mem d} {i j : Nat} (x : Keeps m n i) (le : j ≤ i) :
    Keeps m n j := fun a ha => x a (Nat.lt_of_lt_of_le ha le)

theorem Tuple.keep {m n : Mem d} {base stop : Nat} {xs : List Nat} (h : Tuple m base xs)
    (k : Keeps m n stop) (room : base + xs.length < stop) : Tuple n base xs := by
  refine ⟨(k _ (by omega)).trans h.length,fun j hj => ?_⟩
  exact (k _ (by omega)).trans (h.data j hj)

end Leftmost.RAM.VM

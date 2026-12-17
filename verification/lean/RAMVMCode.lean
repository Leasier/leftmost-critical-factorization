import RAMVMBin
import RAMVMCopy

/-!
# Static allocation and compilation

Each tuple consists of a length and at most `k` payload words. A block
reads the argument at `src` and writes its result at `b`, either in place
or in a higher, disjoint region. Scratch space starts at `free`. A fan
computes its right child in scratch and saves that result while the left
child runs. Both children can read the original argument directly.
-/

namespace Leftmost.RAM.VM

def moveTuple (src b : Nat) : List Instr :=
  if src = b then [] else cloneBlock src b

def prim (src b : Nat) : Prim → List Instr
  | .id => moveTuple src b
  | .nil => [.mov (.cell b) (.lit 0)]
  | .lit v => [.mov (.cell (b+1)) (.lit v),.mov (.cell b) (.lit 1)]
  | .take j => moveTuple src b ++ [.calc (.cell b) .min (.cell b) (.lit j)]
  | .drop j => dropBlock src b j
  | .bin op => binary src b op

def above (k b : Nat) := b + (k+1)

def projection? : Code → Option Nat
  | .seq (.prim (.drop j)) (.prim (.take 1)) => some j
  | _ => none

/-- Read at most one field from `b` into `a`. The test on the tuple length
makes an absent field an empty tuple. A statically out-of-range index
requires no payload access, even for a zero-capacity region. -/
def project (k b a j : Nat) : List Instr :=
  if j < k then
    [.mov (.cell (a+1)) (.cell (b+1+j)), .calc (.cell a) .lt (.lit j) (.cell b)]
  else [.mov (.cell a) (.lit 0)]

def literal? : Code → Option Nat
  | .prim (.lit v) => some v
  | _ => none

/-- Append a known literal without copying the argument into scratch. -/
def pushWord (b v : Nat) : List Instr :=
  [.calc .j .add (.lit (b+1)) (.cell b), .mov .sink (.lit v),
   .calc (.cell b) .add (.cell b) (.lit 1)]

def pairAt (b free : Nat) (p q : List Instr) :=
  q ++ (p ++ joinBlock b free)

def select (b : Nat) (p q : List Instr) :=
  .zero (.cell (b+1)) (p.length+1) :: (p ++ (.zero (.lit 0) q.length :: q))

def branch (free : Nat) (g p q : List Instr) :=
  g ++ select free p q

def repeatBlock (b : Nat) (p : List Instr) :=
  let tail := dropBlock b b 1
  p ++ (.zero (.cell (b+1)) (tail.length+1) ::
    (tail ++ (.back (p.length+1+tail.length) :: tail)))

def emitAt (k src b free : Nat) : Code → List Instr
  | .prim op => prim src b op
  | .seq p q =>
    match projection? (.seq p q) with
    | some j => project k src b j
    | none =>
      if p = .prim .id then emitAt k src b free q
      else emitAt k src b free p ++ emitAt k b b free q
  | .fan p q =>
    match literal? q with
    | some v => emitAt k src b free p ++ pushWord b v
    | none => pairAt b free (emitAt k src b (above k free) p)
        (emitAt k src free (above k free) q)
  | .cond g p q => branch free (emitAt k src free (above k free) g)
      (emitAt k src b free p) (emitAt k src b free q)
  | .loop p => moveTuple src b ++ repeatBlock b (emitAt k b b free p)

def emit (k b : Nat) (p : Code) := emitAt k b b (above k b) p

/-- Scratch regions beyond the current argument. Both arms of a fan
share the scratch space above the saved right result. -/
def temps : Code → Nat
  | .prim _ => 0
  | .seq p q => max (temps p) (temps q)
  | .fan p q =>
    match literal? q with
    | some _ => temps p
    | none => 1 + max (temps p) (temps q)
  | .cond g p q => max (1 + temps g) (max (temps p) (temps q))
  | .loop p => temps p

def regions (p : Code) := temps p + 1

def cells (k : Nat) (p : Code) := regions p * (k+1)

theorem regions_pos (p : Code) : 0 < regions p := Nat.succ_pos _

theorem room {k b d : Nat} {p : Code} (h : b + cells k p ≤ d) : b+k < d := by
  have := Nat.le_mul_of_pos_left (k+1) (regions_pos p)
  unfold cells at h
  omega

/-- A loop may first copy the input, then drop the tag from the
result of its body. The back edge skips the initial copy. -/
def factor (k : Nat) := 12*k + 7

/-- Every saved word below the scratch area and outside the working
tuple survives, even when saved regions separate the two areas. -/
def Frame (m n : Mem d) (b k free : Nat) : Prop :=
  ∀ j, j < b ∨ (b+k < j ∧ j < free) → read n j = read m j

variable {k src b free d pc t u : Nat} {e : Env} {p q : List Instr} {xs ys zs : List Nat}

theorem Frame.trans {m n o : Mem d} (h : Frame m n b k free) (g : Frame n o b k free) :
    Frame m o b k free := fun j hj => (g j hj).trans (h j hj)

theorem Frame.keeps {m n : Mem d} (h : Frame m n b k free) : Keeps m n b :=
  fun j hj => h j (.inl hj)

/-- A specification for any placement in a larger program. Register
contents and unused storage may be arbitrary on entry. -/
def Block (e : Env) (d k src b free : Nat) (p : List Instr) (xs ys : List Nat) (time : Nat) :=
  ∀ {pc} {s : File d}, At e pc p → Tuple s.mem src xs →
    ∃ a : File d, Runs e pc s (pc+p.length) a time ∧
      Tuple a.mem b ys ∧ Frame s.mem a.mem b k free

theorem Block.mono (h : Block e d k src b free p xs ys t) (le : t ≤ u) :
    Block e d k src b free p xs ys u := by
  intro pc s here x
  obtain ⟨a,r,y,keep⟩ := h here x
  exact ⟨a,r.mono le,y,keep⟩

theorem Block.seq (x : Block e d k src b free p xs ys t) (y : Block e d k b b free q ys zs u) :
    Block e d k src b free (p++q) xs zs (t+u) := by
  intro pc s here input
  obtain ⟨a,r,m,keep⟩ := x here.left input
  obtain ⟨f,v,z,safe⟩ := y here.right m
  rw [List.length_append,← Nat.add_assoc]
  exact ⟨f,r.trans v,z,keep.trans safe⟩

theorem clear {s : File d} (h : b < d) :
    Tuple (write s.mem b 0) b [] ∧ Frame s.mem (write s.mem b 0) b k free := by
  refine ⟨⟨read_write _ h _,by simp⟩,fun j hj => read_other _ (by omega) _⟩

theorem moveTuple_run (hd : Fits e.n e.k d) (whereTo : src = b ∨ src+k < b)
    (avail : b+k < d) (hx : xs.length ≤ k) :
    Block e d k src b free (moveTuple src b) xs xs (6*k+5) := by
  intro pc s here x
  unfold moveTuple at here ⊢
  by_cases eq : src = b
  · subst src
    rw [ite_eq_left rfl]
    exact ⟨s,(Runs.refl _ _).mono (Nat.zero_le _),x,fun _ _ => rfl⟩
  · rw [ite_eq_right eq] at here ⊢
    obtain ⟨a,r,out,kept⟩ := clone_run hd here x (by omega) (by omega)
    exact ⟨a,r.mono (by omega),out,fun i hi => kept i (by omega)⟩

private theorem take_run {j : Nat} (hd : Fits e.n e.k d) (avail : b+k < d)
    (size : xs.length ≤ k) :
    Block e d k b b free [.calc (.cell b) .min (.cell b) (.lit j)] xs (xs.take j) 1 := by
  intro pc s here input
  let m := write s.mem b (min xs.length j)
  have value : Machine.alu e.same e.n e.width .min xs.length j = min xs.length j :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (show min xs.length j ≤ d by omega) hd)
  have r : Runs e pc s (pc+1) {s with mem := m} 1 :=
    Runs.one here.head (by simp [Instr.exec,Arg.get,Dest.put,input.length,value,m])
  refine ⟨_,r,⟨?_,?_⟩,fun i hi => read_other _ (by omega) _⟩
  · rw [show read m b = min xs.length j from read_write _ (by omega) _,
      List.length_take,Nat.min_comm]
  · intro i hi
    dsimp only [m]
    rw [read_other _ (by omega),List.getElem_take]
    apply input.data

theorem prim_run {op : Prim} {w : Nat → Nat} (hs : Machine.Agree e.same w e.n)
    (hd : Fits e.n e.k d) (hk : k ≤ e.k) (whereTo : src = b ∨ src+k < b) (avail : b+k < d)
    (x : Bound e.n k xs) (y : Bound e.n k (op.run w e.n xs)) :
    Block e d k src b free (prim src b op) xs (op.run w e.n xs) (factor k) := by
  intro pc s here input
  have size := x.1
  have dest := y.1
  cases op with
  | id =>
    exact Block.mono (moveTuple_run (free := free) hd whereTo avail size)
      (by unfold factor; omega) here input
  | nil =>
    exact ⟨{s with mem := write s.mem b 0},
      (Runs.one here.head (s := s) (q := pc+1) (a := {s with mem := write s.mem b 0})
        rfl).mono (by unfold factor; omega),clear (by omega)⟩
  | lit v =>
    change 1 ≤ k at dest
    have init : Runs e pc s (pc+1) {s with mem := write s.mem (b+1) v} 1 :=
      Runs.one here.head rfl
    have save : Runs e (pc+1) {s with mem := write s.mem (b+1) v} (pc+2)
        {s with mem := write (write s.mem (b+1) v) b 1} 1 :=
      Runs.one here.tail.head rfl
    obtain ⟨out, kept⟩ := single (m := s.mem) (v := v) (b := b) (by omega)
    exact ⟨_,(init.trans save).mono (by unfold factor; omega),out,fun j hj => kept j (by omega)⟩
  | bin op =>
    change 1 ≤ k at dest
    obtain ⟨a,r,out,kept⟩ := binary_run hs hd here input (by omega) (by omega)
      ((y.2 _ (.head _)).mono hk)
    exact ⟨a,r.mono (by unfold factor; omega),out,fun j hj => kept j (by omega)⟩
  | drop j =>
    change (xs.drop j).length ≤ k at dest
    obtain ⟨a,r,out,kept⟩ := drop_run hd here input (by omega) (by omega)
    exact ⟨a,r.mono (by unfold factor; omega),out,fun i hi => kept i (by omega)⟩
  | take j =>
    exact Block.mono (Block.seq (moveTuple_run (free := free) hd whereTo avail size)
      (take_run (j := j) hd avail size)) (by unfold factor; omega) here input

end Leftmost.RAM.VM

import RAMVMBin
import RAMVMCopy

/-!
# Static allocation and compilation

Each tuple consists of a length and at most `k` payload words. Code
working at base `b` leaves all cells below `b` untouched. A fan saves
two results above its argument. A conditional computes its test above
its argument. Sequencing and the back edge reuse the same addresses.
-/

namespace Leftmost.RAM.VM

def prim (b : Nat) : Prim → List Instr
  | .id => []
  | .nil => [.mov (.cell b) (.lit 0)]
  | .lit v => [.mov (.cell (b+1)) (.lit v),.mov (.cell b) (.lit 1)]
  | .take j => [.calc (.cell b) .min (.cell b) (.lit j)]
  | .drop j => dropBlock b j
  | .bin op => binary b op

def above (k b : Nat) := b + (k+1)

def pair (k b : Nat) (p q : List Instr) :=
  let l := above k b
  let r := above k l
  cloneBlock b l ++ (p ++ (cloneBlock b r ++ (q ++ (joinBlock l r ++
    (.mov (.cell b) (.lit 0) :: joinBlock b l)))))

def select (b : Nat) (p q : List Instr) :=
  .zero (.cell (b+1)) (p.length+1) :: (p ++ (.zero (.lit 0) q.length :: q))

def branch (k b : Nat) (g p q : List Instr) :=
  cloneBlock b (above k b) ++ (g ++ select (above k b) p q)

def repeatBlock (b : Nat) (p : List Instr) :=
  let tail := dropBlock b 1
  p ++ (.zero (.cell (b+1)) (tail.length+1) ::
    (tail ++ (.back (p.length+1+tail.length) :: tail)))

def emit (k : Nat) (b : Nat) : Code → List Instr
  | .prim op => prim b op
  | .seq p q => emit k b p ++ emit k b q
  | .fan p q => pair k b (emit k (above k b) p) (emit k (above k (above k b)) q)
  | .cond g p q => branch k b (emit k (above k b) g) (emit k b p) (emit k b q)
  | .loop p => repeatBlock b (emit k b p)

/-- Number of simultaneously live tuple regions. -/
def regions : Code → Nat
  | .prim _ => 1
  | .seq p q => max (regions p) (regions q)
  | .fan p q => max (1 + regions p) (2 + regions q)
  | .cond g p q => max (1 + regions g) (max (regions p) (regions q))
  | .loop p => regions p

def cells (k : Nat) (p : Code) := regions p * (k+1)

theorem regions_pos (p : Code) : 0 < regions p := by
  induction p <;> simp only [regions] <;> omega

theorem room {k b d : Nat} {p : Code} (h : b + cells k p ≤ d) : b+k < d := by
  have := Nat.le_mul_of_pos_left (k+1) (regions_pos p)
  unfold cells at h
  omega

def factor (k : Nat) := 41 * (k+1)

/-- A specification for any placement in a larger program. Register
contents and unused storage may be arbitrary on entry. -/
def Block (e : Env) (d b : Nat) (p : List Instr) (xs ys : List Nat) (time : Nat) :=
  ∀ {pc} {s : File d}, At e pc p → Tuple s.mem b xs →
    ∃ a : File d, Runs e pc s (pc+p.length) a time ∧
      Tuple a.mem b ys ∧ Keeps s.mem a.mem b

variable {k b d pc t u : Nat} {e : Env} {p q : List Instr} {xs ys zs : List Nat}

theorem Block.mono (h : Block e d b p xs ys t) (le : t ≤ u) :
    Block e d b p xs ys u := by
  intro pc s here x
  obtain ⟨a,r,y,keep⟩ := h here x
  exact ⟨a,r.mono le,y,keep⟩

theorem Block.seq (x : Block e d b p xs ys t) (y : Block e d b q ys zs u) :
    Block e d b (p++q) xs zs (t+u) := by
  intro pc s here input
  obtain ⟨a,r,m,keep⟩ := x here.left input
  obtain ⟨f,v,z,safe⟩ := y here.right m
  rw [List.length_append,← Nat.add_assoc]
  exact ⟨f,r.trans v,z,(keep.trans safe).mono (by omega)⟩

theorem clear {s : File d} (h : b < d) :
    Tuple (write s.mem b 0) b [] ∧ Keeps s.mem (write s.mem b 0) b := by
  refine ⟨⟨read_write _ h _,by simp⟩,fun j hj => read_other _ (by omega) _⟩

theorem prim_run {op : Prim} {w : Nat → Nat} (hs : Machine.Agree e.same w e.n)
    (hd : Fits e.n e.k d) (hk : k ≤ e.k) (avail : b+k < d)
    (x : Bound e.n k xs) (y : Bound e.n k (op.run w e.n xs)) :
    Block e d b (prim b op) xs (op.run w e.n xs) (factor k) := by
  intro pc s here input
  have size := x.1
  have dest := y.1
  cases op with
  | id => exact ⟨s,(Runs.refl _ _).mono (Nat.zero_le _),input,fun _ _ => rfl⟩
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
    exact ⟨_,(init.trans save).mono (by unfold factor; omega),single (by omega)⟩
  | bin op =>
    change 1 ≤ k at dest
    obtain ⟨a,r,out,kept⟩ := binary_run hs hd here input (by omega) (by omega)
      ((y.2 _ (.head _)).mono hk)
    exact ⟨a,r.mono (by unfold factor; omega),out,kept⟩
  | drop j =>
    obtain ⟨a,r,out,kept⟩ := drop_run hd here input (by omega)
    exact ⟨a,r.mono (by unfold factor; omega),out,kept⟩
  | take j =>
    let m := write s.mem b (min xs.length j)
    have value : Machine.alu e.same e.n e.width .min xs.length j = min xs.length j :=
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (show min xs.length j ≤ d by omega) hd)
    have r : Runs e pc s (pc+1) {s with mem := m} 1 :=
      Runs.one here.head (by simp [Instr.exec,Arg.get,Dest.put,input.length,value,m])
    refine ⟨_,r.mono (by unfold factor; omega),⟨?_,?_⟩,fun i hi => read_other _ (by omega) _⟩
    · change read m b = (xs.take j).length
      rw [read_write _ (by omega),List.length_take,Nat.min_comm]
    · intro i hi
      change i < (xs.take j).length at hi
      change read m (b+1+i) = (xs.take j)[i]
      rw [read_other _ (by omega),List.getElem_take]
      apply input.data

end Leftmost.RAM.VM

import RAMVMSafetyFile

/-!
# Memory ports of one instruction

There are at most two data operands, at most one data destination,
and at most one comparison of two symbols. The listed data addresses
are requests. The memory primitives check bounds before accessing a
cell. A failed read returns zero and an out-of-range write has no effect.
-/

namespace Leftmost.RAM.VM

open Machine

variable {d n k pc i : Nat} {s : File d} {op : Instr} {e : Env}

def Instr.letters (n : Nat) (s : File d) : Instr → Option (Nat × Nat)
  | .calc _ .sym x y =>
    if n = 0 then none else some (idx n (x.get s),idx n (y.get s))
  | _ => none

theorem read_outside (m : Mem d) (h : d ≤ i) : read m i = 0 := by
  rw [read,Vector.getElem?_eq_none h]
  rfl

theorem write_outside (m : Mem d) (v : Nat) (h : d ≤ i) : write m i v = m := by
  rw [write,dite_eq_right (Nat.not_lt_of_ge h)]

theorem Instr.read_count (op : Instr) (s : File d) : (op.reads s).length ≤ 2 := by
  unfold reads
  cases op.left.address s <;> cases op.right.address s <;> simp

private theorem Arg.same_read (x : Arg) (m : Mem d)
    (same : ∀ i, x.address s = some i → i < d → read m i = read s.mem i) :
    x.get {s with mem := m} = x.get s := by
  have eq (i : Nat) (h : x.address s = some i) : read m i = read s.mem i := by
    by_cases inside : i < d
    · exact same i h inside
    have out := Nat.le_of_not_gt inside
    rw [read_outside _ out,read_outside _ out]
  cases x with
  | cell | source => exact eq _ rfl
  | _ => rfl

/-- No other memory cells affect the branch or the word computed. -/
theorem Instr.read_local (op : Instr) (e : Env) (pc : Nat) (s : File d) (m : Mem d)
    (same : ∀ i ∈ op.reads s, i < d → read m i = read s.mem i) :
    op.nextPC pc {s with mem := m} = op.nextPC pc s ∧
      op.value e {s with mem := m} = op.value e s := by
  have l := Arg.same_read (s := s) op.left m (fun i hi => same i (by simp [reads,hi]))
  have r := Arg.same_read (s := s) op.right m (fun i hi => same i (by simp [reads,hi]))
  cases op <;> simp only [left,right] at l r <;> simp [nextPC,value,l,r]

private theorem Dest.put_other (dest : Dest) (v : Nat) (h : dest.address s ≠ some i) :
    read (dest.put s v).mem i = read s.mem i := by
  cases dest with
  | cell | sink => exact read_other _ (fun e => h (congrArg some e)) _
  | _ => rfl

/-- All cells outside the single optional destination are preserved. -/
theorem Instr.write_local (op : Instr) (e : Env) (s : File d) (h : op.target s ≠ some i) :
    read (op.after e s).mem i = read s.mem i := by
  unfold target at h
  unfold after
  cases eq : op.dst with
  | none => rfl
  | some dest =>
    exact dest.put_other _ (by simpa [eq] using h)

theorem Instr.letter_bounds {a b : Nat} (h : op.letters n s = some (a,b)) :
    a < n ∧ b < n := by
  cases op with
  | «calc» dst op x y =>
    cases op <;> try contradiction
    rw [letters] at h
    split at h
    · contradiction
    · rename_i pos
      cases h
      exact ⟨idx_lt pos _,idx_lt pos _⟩
  | _ => contradiction

theorem Instr.letter_local (op : Instr) (e : Env) (s : File d)
    (other : Nat → Nat → Bool)
    (same : ∀ i j, op.letters e.n s = some (i,j) → other i j = e.same i j) :
    op.value {e with same := other} s = op.value e s := by
  cases op with
  | «calc» dst op x y =>
    cases op <;> try rfl
    by_cases z : e.n = 0
    · simp [value,alu,z,Env.width]
    · have eq := same (idx e.n (x.get s)) (idx e.n (y.get s)) (by simp [letters,z])
      simp only [value,alu,eq]
      rfl
  | _ => rfl

theorem FileFits.source (ok : FileFits n k s) (x : Arg) (lim : Fits n k x.payload)
    (hx : x.address s = some i) : Fits n k i := by
  cases x with
  | cell => cases hx; exact lim
  | source => cases hx; exact ok.i
  | _ => contradiction

theorem FileFits.reads (ok : FileFits n k s) (lim : Fits n k op.limit)
    (mem : i ∈ op.reads s) : Fits n k i := by
  simp only [Instr.reads,List.mem_append,Option.mem_toList] at mem
  rcases mem with l|r
  · exact ok.source _ (fits_below lim op.operands.1) l
  · exact ok.source _ (fits_below lim op.operands.2) r

theorem FileFits.target (ok : FileFits n k s) (lim : Fits n k op.limit) :
    Fits n k ((op.target s).getD 0) := by
  have dest (a : Dest) (h : a.payload ≤ op.limit) : Fits n k ((a.address s).getD 0) := by
    cases a with
    | cell => exact fits_below lim h
    | sink => exact ok.j
    | _ => exact fits_zero _ _
  cases op with
  | mov dst _ | «calc» dst _ _ _ => exact dest dst (Nat.le_max_left _ _)
  | _ => exact fits_zero _ _

end Leftmost.RAM.VM

import RAMVM

/-!
# Compiling a binary operation

The input tuple can even be empty. A missing operand is zero. Separate
guards on the length prevent either operand load past the payload.
-/

namespace Leftmost.RAM.VM

open Machine

def operands (b : Nat) : List Instr :=
  [.mov .i (.lit 0), .mov .j (.lit 0),
   .zero (.cell b) 4,
   .mov .i (.cell (b+1)),
   .calc .tmp .sub (.cell b) (.lit 1),
   .zero .tmp 1,
   .mov .j (.cell (b+2))]

def binary (src b : Nat) (op : Bin) : List Instr :=
  operands src ++ [.calc (.cell (b+1)) op .i .j, .mov (.cell b) (.lit 1)]

variable {d pc b : Nat} {e : Env} {s : File d} {xs : List Nat} {op : Bin}

private theorem first (h : At e pc (operands b)) (s : File d) :
    Runs e pc s (pc+2) {s with i := 0, j := 0} 2 := by
  unfold operands at h
  have one : Runs e pc s (pc+1) {s with i := 0} 1 := Runs.one h.head rfl
  exact one.trans (Runs.one h.tail.head rfl)

theorem operands_run (hd : Fits e.n e.k d) (h : At e pc (operands b))
    (x : Tuple s.mem b xs) (room : b + xs.length < d) :
    ∃ a : File d, Runs e pc s (pc+(operands b).length) a 7 ∧
      a.mem = s.mem ∧ a.i = xs.headD 0 ∧ a.j = xs.tail.headD 0 := by
  have init := first h s
  let start := {s with i := 0, j := 0}
  unfold operands at h
  have test := h.tail.tail
  cases xs with
  | nil =>
    have skip : Runs e (pc+2) start (pc+7) start 1 :=
      Runs.one test.head (by simp [Instr.exec,Arg.get,start,x.length])
    exact ⟨start,(init.trans skip).mono (by decide),rfl,rfl,rfl⟩
  | cons l rest =>
    rw [List.length_cons] at room
    have len : read s.mem b = rest.length+1 := x.length
    have go : Runs e (pc+2) start (pc+3) start 1 :=
      Runs.one test.head (by simp [Instr.exec,Arg.get,start,len])
    let left := {start with i := l}
    have lval : read s.mem (b+1) = l := x.data 0 (by simp)
    have getL : Runs e (pc+3) start (pc+4) left 1 :=
      Runs.one test.tail.head (by simp [Instr.exec,Arg.get,Dest.put,start,left,lval])
    let ready := {left with tmp := rest.length}
    have minus : alu e.same e.n e.width .sub (rest.length+1) 1 = rest.length := by
      change (rest.length+1-1) % _ = _
      rw [Nat.add_sub_cancel]
      apply Nat.mod_eq_of_lt
      exact Nat.lt_of_le_of_lt (by omega) hd
    have dec : Runs e (pc+4) left (pc+5) ready 1 :=
      Runs.one test.tail.tail.head
        (by simp [Instr.exec,Arg.get,Dest.put,start,left,ready,len,minus])
    have prefixRun := ((init.trans go).trans getL).trans dec
    have right := test.tail.tail.tail
    cases rest with
    | nil =>
      have stop : Runs e (pc+5) ready (pc+7) ready 1 :=
        Runs.one right.head (by simp [Instr.exec,Arg.get,ready])
      exact ⟨_,(prefixRun.trans stop).mono (by decide),rfl,rfl,rfl⟩
    | cons r tail =>
      rw [List.length_cons] at room
      have more : Runs e (pc+5) ready (pc+6) ready 1 :=
        Runs.one right.head (by simp [Instr.exec,Arg.get,ready])
      have rval : read s.mem (b+2) = r := x.data 1 (by simp)
      have getR : Runs e (pc+6) ready (pc+7) {ready with j := r} 1 :=
        Runs.one right.tail.head
          (by simp [Instr.exec,Arg.get,Dest.put,start,left,ready,rval])
      exact ⟨_,(prefixRun.trans more).trans getR,rfl,rfl,rfl⟩

theorem single {m : Mem d} {v : Nat} (room : b+1 < d) :
    Tuple (write (write m (b+1) v) b 1) b [v] ∧
      ∀ j, j < b ∨ b+1 < j → read (write (write m (b+1) v) b 1) j = read m j := by
  refine ⟨⟨read_write _ (by omega) _,?_⟩,?_⟩
  · intro j hj
    have : j = 0 := by simp at hj; omega
    subst j
    rw [read_other _ (by omega),read_write _ room]
    rfl
  · intro j hj
    rw [read_other _ (by omega),read_other _ (by omega)]

theorem binary_run {src : Nat} {w : Nat → Nat} (hs : Agree e.same w e.n) (hd : Fits e.n e.k d)
    (h : At e pc (binary src b op)) (x : Tuple s.mem src xs)
    (room : src + xs.length < d) (dest : b+1 < d)
    (small : Fits e.n e.k (op.run w e.n (xs.headD 0) (xs.tail.headD 0))) :
    ∃ a : File d, Runs e pc s (pc+(binary src b op).length) a 9 ∧
      Tuple a.mem b [op.run w e.n (xs.headD 0) (xs.tail.headD 0)] ∧
      ∀ j, j < b ∨ b+1 < j → read a.mem j = read s.mem j := by
  unfold binary at h
  obtain ⟨a,run,mem,l,r⟩ := operands_run hd h.left x room
  let v := op.run w e.n (xs.headD 0) (xs.tail.headD 0)
  let data := {a with mem := write s.mem (b+1) v}
  have calcStep : Runs e (pc+7) a (pc+8) data 1 := by
    apply Runs.one h.right.head
    simp only [Instr.exec,Arg.get,Dest.put,l,r,mem,Env.width,alu_eq hs small,data,v]
    rfl
  have save : Runs e (pc+8) data (pc+9) {data with mem := write data.mem b 1} 1 :=
    Runs.one h.right.tail.head rfl
  exact ⟨_,(run.trans calcStep).trans save,single dest⟩

end Leftmost.RAM.VM

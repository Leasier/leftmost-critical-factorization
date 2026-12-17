import RAMVM

/-!
# A forward copy loop

Each pass reads one word through `i` and writes it through `j`. A positive
remaining count implies that both cursors are strictly inside the bank.
An empty range needs only the initial zero test. Forward copying permits overlaps
when the destination starts at or before the source. When the destination
is higher, the complete source must precede it.
-/

namespace Leftmost.RAM.VM.Forward

variable {d pc : Nat} {e : Env} {s : File d}
variable {p : List Instr} {dst : Dest} {a b : Arg}

def code : List Instr :=
  [.zero .rem 5,
   .mov .sink .source,
   .calc .i .add .i (.lit 1),
   .calc .j .add .j (.lit 1),
   .calc .rem .sub .rem (.lit 1),
   .back 5]

def Words (m : Mem d) (start : Nat) (xs : List Nat) : Prop :=
  ∀ j, ∀ hj : j < xs.length, read m (start + j) = xs[j]

theorem mov (h : At e pc (.mov dst a :: p)) (s : File d)
    (access : (Instr.mov dst a).InBounds s := by check_ports) :
    Runs e pc s (pc + 1) (dst.put s (a.get s)) 1 :=
  Runs.one h.head rfl access

theorem add (hd : Fits e.n e.k d) (h : At e pc (.calc dst .add a b :: p)) (s : File d)
    (small : a.get s + b.get s ≤ d)
    (access : (Instr.calc dst .add a b).InBounds s := by check_ports) :
    Runs e pc s (pc + 1) (dst.put s (a.get s + b.get s)) 1 := by
  have same : Machine.alu e.same e.n e.width .add (a.get s) (b.get s) = a.get s + b.get s :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt small hd)
  exact Runs.one h.head (by rw [Instr.exec, same]) access

theorem sub (hd : Fits e.n e.k d) (h : At e pc (.calc dst .sub a b :: p)) (s : File d)
    (small : a.get s - b.get s ≤ d)
    (access : (Instr.calc dst .sub a b).InBounds s := by check_ports) :
    Runs e pc s (pc + 1) (dst.put s (a.get s - b.get s)) 1 := by
  have same : Machine.alu e.same e.n e.width .sub (a.get s) (b.get s) = a.get s - b.get s :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt small hd)
  exact Runs.one h.head (by rw [Instr.exec, same]) access

private def advance (s : File d) : File d :=
  {s with
    mem := write s.mem s.j (read s.mem s.i)
    i := s.i + 1
    j := s.j + 1
    rem := s.rem - 1}

private theorem pass (hd : Fits e.n e.k d) (h : At e pc code) (more : 0 < s.rem)
    (src : s.i + s.rem ≤ d) (dest : s.j + s.rem ≤ d) :
    Runs e pc s pc (advance s) 6 := by
  unfold code at h
  let u := {s with mem := write s.mem s.j (read s.mem s.i)}
  let v := {u with i := s.i + 1}
  let w := {v with j := s.j + 1}
  have guard : Runs e pc s (pc + 1) s 1 :=
    Runs.one h.head (by simp [Instr.exec, Arg.get, Nat.ne_of_gt more])
  have copy : Runs e (pc + 1) s (pc + 2) u 1 := mov h.tail s
  have incI : Runs e (pc + 2) u (pc + 3) v 1 :=
    add hd h.tail.tail u (show s.i + 1 ≤ d by omega)
  have incJ : Runs e (pc + 3) v (pc + 4) w 1 :=
    add hd h.tail.tail.tail v (show s.j + 1 ≤ d by omega)
  have dec : Runs e (pc + 4) w (pc + 5) (advance s) 1 :=
    sub hd h.tail.tail.tail.tail w (show s.rem - 1 ≤ d by omega)
  have back : Runs e (pc + 5) (advance s) pc (advance s) 1 :=
    Runs.one h.tail.tail.tail.tail.tail.head (by simp [Instr.exec])
  exact ((((guard.trans copy).trans incI).trans incJ).trans dec).trans back

theorem run_copy (hd : Fits e.n e.k d) (h : At e pc code)
    {xs : List Nat} (count : s.rem = xs.length) (data : Words s.mem s.i xs)
    (src : s.i + s.rem ≤ d) (dest : s.j + s.rem ≤ d)
    (safe : s.j ≤ s.i ∨ s.i + s.rem ≤ s.j) :
    ∃ out : File d, Runs e pc s (pc + code.length) out (6 * xs.length + 1) ∧
      Words out.mem s.j xs ∧
      ∀ j, j < s.j ∨ s.j + xs.length ≤ j → read out.mem j = read s.mem j := by
  induction xs generalizing s with
  | nil =>
    have test : s.rem = 0 := count
    unfold code at h
    refine ⟨s, ?_, fun j hj => False.elim (Nat.not_lt_zero j hj), fun _ _ => rfl⟩
    exact Runs.one h.head (by simp [Instr.exec, Arg.get, test, code])
  | cons x xs ih =>
    rw [List.length_cons] at count
    have start := pass hd h (s := s) (by omega) src dest
    have tail : Words (advance s).mem (advance s).i xs := by
      intro j hj
      have eq := data (j + 1) (Nat.succ_lt_succ hj)
      rw [List.getElem_cons_succ] at eq
      dsimp only [advance]
      rw [read_other _ (by omega), Nat.add_assoc, Nat.add_comm 1 j]
      exact eq
    obtain ⟨out, rest, copied, kept⟩ := ih (s := advance s)
      (by simp [advance, count]) tail (by dsimp only [advance]; omega)
      (by dsimp only [advance]; omega) (by dsimp only [advance]; omega)
    have written : read (advance s).mem s.j = x := by
      dsimp only [advance]
      rw [read_write _ (by omega)]
      exact data 0 (by simp)
    dsimp only [advance] at kept
    refine ⟨out, (start.trans rest).mono (by rw [List.length_cons]; omega), ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => exact (kept s.j (.inl (Nat.lt_succ_self _))).trans written
      | succ j =>
        rw [List.getElem_cons_succ, Nat.add_comm j 1, ← Nat.add_assoc]
        exact copied j (Nat.lt_of_succ_lt_succ hj)
    · intro j hj
      rw [List.length_cons] at hj
      rw [kept _ (by omega), read_other _ (by omega)]

end Leftmost.RAM.VM.Forward

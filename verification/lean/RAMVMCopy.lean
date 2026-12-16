import RAMVMCopyLoop

/-!
# Tuple copying, concatenation and dropping

Each block installs the new length and enters the same forward loop.
The loop copies the payload, one word at a time. The register `i` points
to the next source word, `j` to the next destination and `rem` holds the
number of words still to be copied. Dropping computes the retained length
by saturating subtraction before forming any address.
-/

namespace Leftmost.RAM.VM

open Forward

variable {d pc src dst base count : Nat} {e : Env} {s : File d} {xs ys : List Nat}

def cloneBlock (src dst : Nat) : List Instr :=
  [.mov .i (.lit (src + 1)), .mov .j (.lit (dst + 1)),
   .mov .rem (.cell src), .mov (.cell dst) .rem] ++ Forward.code

def joinBlock (dst src : Nat) : List Instr :=
  [.mov .i (.lit (src + 1)), .calc .j .add (.lit (dst + 1)) (.cell dst),
   .mov .rem (.cell src), .calc (.cell dst) .add (.cell dst) .rem] ++ Forward.code

def dropBlock (base count : Nat) : List Instr :=
  [.calc .rem .sub (.cell base) (.lit count), .calc .i .sub (.cell base) .rem,
   .calc .i .add (.lit (base + 1)) .i, .mov .j (.lit (base + 1)),
   .mov (.cell base) .rem] ++ Forward.code

private def ready (s : File d) (base start : Nat) (xs ys : List Nat) : File d :=
  {s with
    mem := write s.mem base (xs ++ ys).length
    i := start
    j := base + 1 + xs.length
    rem := ys.length}

/-- The destination can have an existing prefix. The source must also
avoid the length word, which is written before entering the loop. -/
private theorem ready_run (hd : Fits e.n e.k d) (h : At e pc Forward.code)
    {start : Nat} (initial : Words s.mem (base + 1) xs) (data : Words s.mem start ys)
    (src : start + ys.length ≤ d) (dest : base + (xs ++ ys).length < d)
    (safe : base + 1 + xs.length ≤ start ∨ start + ys.length ≤ base) :
    ∃ out : File d,
      Runs e pc (ready s base start xs ys) (pc + Forward.code.length) out (6 * ys.length + 1) ∧
      Tuple out.mem base (xs ++ ys) ∧ Keeps s.mem out.mem base := by
  let u := ready s base start xs ys
  have room := dest
  rw [List.length_append] at room
  have source : Words u.mem u.i ys := by
    intro j hj
    dsimp only [u, ready]
    rw [read_other _ (by omega)]
    exact data j hj
  obtain ⟨out, copy, written, kept⟩ := run_copy hd h (s := u) rfl source src
    (by dsimp only [u, ready]; omega) (by dsimp only [u, ready]; omega)
  dsimp only [u, ready] at written kept
  refine ⟨out, copy, ⟨?_, ?_⟩, ?_⟩
  · rw [kept _ (by omega), read_write _ (by omega)]
  · intro j hj
    by_cases before : j < xs.length
    · rw [kept _ (by omega), read_other _ (by omega), List.getElem_append_left before]
      exact initial j before
    · rw [List.getElem_append_right (by omega : xs.length ≤ j)]
      rw [show base + 1 + j = base + 1 + xs.length + (j - xs.length) by omega]
      exact written _ (by rw [List.length_append] at hj; omega)
  · intro j hj
    rw [kept _ (by omega), read_other _ (by omega)]

private theorem empty (m : Mem d) (i : Nat) : Words m i [] :=
  fun j hj => False.elim (Nat.not_lt_zero j hj)

/-- Clone a tuple to a separate higher region. -/
theorem clone_run (hd : Fits e.n e.k d) (h : At e pc (cloneBlock src dst))
    (x : Tuple s.mem src xs) (hgap : src + xs.length < dst) (hroom : dst + xs.length < d) :
    ∃ a : File d, Runs e pc s (pc + (cloneBlock src dst).length) a (10 * (xs.length + 1)) ∧
      Tuple a.mem dst xs ∧ Keeps s.mem a.mem dst := by
  unfold cloneBlock at h
  let b := {s with i := src + 1}
  let c := {b with j := dst + 1}
  let f := {c with rem := xs.length}
  have r₁ : Runs e pc s (pc + 1) b 1 := mov h.left s
  have r₂ : Runs e (pc + 1) b (pc + 2) c 1 := mov h.left.tail b
  have r₃ : Runs e (pc + 2) c (pc + 3) f 1 := by
    have r := mov h.left.tail.tail c
    dsimp only [Arg.get, Dest.put, c, b] at r
    rw [x.length] at r
    exact r
  have r₄ : Runs e (pc + 3) f (pc + 4) (ready s dst (src + 1) [] xs) 1 :=
    mov h.left.tail.tail.tail f
  obtain ⟨a, copy, output, kept⟩ :=
    ready_run hd h.right (s := s) (base := dst) (start := src + 1)
      (empty _ _) x.data (by omega) hroom (.inr (by omega))
  exact ⟨a, ((((r₁.trans r₂).trans r₃).trans r₄).trans copy).mono (by omega), output, kept⟩

/-- Preserve the original prefix and append the higher tuple's payload. -/
theorem join_run (hd : Fits e.n e.k d) (h : At e pc (joinBlock dst src))
    (x : Tuple s.mem dst xs) (y : Tuple s.mem src ys)
    (hgap : dst + (xs ++ ys).length < src) (hroom : src + ys.length < d) :
    ∃ a : File d, Runs e pc s (pc + (joinBlock dst src).length) a (10 * (ys.length + 1)) ∧
      Tuple a.mem dst (xs ++ ys) ∧ Keeps s.mem a.mem dst := by
  unfold joinBlock at h
  rw [List.length_append] at hgap
  let b := {s with i := src + 1}
  let c := {b with j := dst + 1 + xs.length}
  let f := {c with rem := ys.length}
  have r₁ : Runs e pc s (pc + 1) b 1 := mov h.left s
  have r₂ : Runs e (pc + 1) b (pc + 2) c 1 := by
    have r := add hd h.left.tail b (by dsimp only [Arg.get, b]; rw [x.length]; omega)
    dsimp only [Arg.get, Dest.put, b] at r
    rw [x.length] at r
    exact r
  have r₃ : Runs e (pc + 2) c (pc + 3) f 1 := by
    have r := mov h.left.tail.tail c
    dsimp only [Arg.get, Dest.put, c, b] at r
    rw [y.length] at r
    exact r
  have r₄ : Runs e (pc + 3) f (pc + 4) (ready s dst (src + 1) xs ys) 1 := by
    have r := add hd h.left.tail.tail.tail f
      (by dsimp only [Arg.get, f, c, b]; rw [x.length]; omega)
    dsimp only [Arg.get, Dest.put, f, c, b] at r
    rw [x.length, ← List.length_append] at r
    exact r
  obtain ⟨a, copy, output, kept⟩ :=
    ready_run hd h.right (s := s) (base := dst) (start := src + 1)
      x.data y.data (by omega) (by rw [List.length_append]; omega) (.inl (by omega))
  exact ⟨a, ((((r₁.trans r₂).trans r₃).trans r₄).trans copy).mono (by omega), output, kept⟩

/-- Drop in place. If the requested count exceeds the length, the
computed source is one past the tuple and the loop makes no reads. -/
theorem drop_run (hd : Fits e.n e.k d) (h : At e pc (dropBlock base count))
    (x : Tuple s.mem base xs) (hroom : base + xs.length < d) :
    ∃ a : File d, Runs e pc s (pc + (dropBlock base count).length) a (10 * (xs.length + 1)) ∧
      Tuple a.mem base (xs.drop count) ∧ Keeps s.mem a.mem base := by
  unfold dropBlock at h
  let rem := xs.length - count
  let skipped := xs.length - rem
  let start := base + 1 + skipped
  let b := {s with rem := rem}
  let c := {b with i := skipped}
  let f := {c with i := start}
  let g := {f with j := base + 1}
  have r₁ : Runs e pc s (pc + 1) b 1 := by
    have r := sub hd h.left s (by dsimp only [Arg.get]; rw [x.length]; omega)
    dsimp only [Arg.get, Dest.put] at r
    rw [x.length] at r
    exact r
  have r₂ : Runs e (pc + 1) b (pc + 2) c 1 := by
    have r := sub hd h.left.tail b (by dsimp only [Arg.get, b]; rw [x.length]; omega)
    dsimp only [Arg.get, Dest.put, b] at r
    rw [x.length] at r
    exact r
  have r₃ : Runs e (pc + 2) c (pc + 3) f 1 :=
    add hd h.left.tail.tail c (show start ≤ d by omega)
  have r₄ : Runs e (pc + 3) f (pc + 4) g 1 := mov h.left.tail.tail.tail f
  have r₅ : Runs e (pc + 4) g (pc + 5) (ready s base start [] (xs.drop count)) 1 := by
    simp only [ready, List.nil_append, List.length_drop]
    exact mov h.left.tail.tail.tail.tail g
  have source : Words s.mem start (xs.drop count) := by
    intro j hj
    rw [List.length_drop] at hj
    rw [List.getElem_drop, show start + j = base + 1 + (count + j) by omega]
    exact x.data _ (by omega)
  obtain ⟨a, copy, output, kept⟩ :=
    ready_run hd h.right (s := s) (base := base) (empty _ _) source
      (by rw [List.length_drop]; omega) (by simp only [List.nil_append, List.length_drop]; omega)
      (.inl (by simp only [List.length_nil]; omega))
  refine ⟨a, (((((r₁.trans r₂).trans r₃).trans r₄).trans r₅).trans copy).mono ?_, output, kept⟩
  rw [List.length_drop]
  omega

end Leftmost.RAM.VM

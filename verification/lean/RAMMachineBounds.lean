import RAMMachineSim

/-!
# Running the machine and bounding its entire working store

A stack cell uses a word and a link. A frame uses a tag, a label, a data
head and a return link, plus the cells it owns. The fixed allowance of 24
words covers the three data heads, the return head, the free-list head,
the instruction tag and operand, the input length and word width, and
temporary registers for operands, results and newly allocated cells.
One step pushes at most two data cells or one frame. The charge counts
cells even when Lean could share their representation.

The program is read-only. A code reference is charged as a single table
index, with a proof that it decodes to the indicated label. The auxiliary
`run` fuel, step count and proof history are external observations.
-/

namespace Leftmost.RAM.Machine

variable {C : Config} {p : Code} {r : List Frame} {s u v : State}
variable {w : Nat → Nat} {same : Nat → Nat → Bool} {n k t i : Nat} {x y : List Nat}

/-- External observation of the machine after exactly `t` instructions.
No successful observation exists strictly after halting. -/
def run (C : Config) : Nat → State → Option State
  | 0, s => some s
  | t+1, s => (C.step s).bind (run C t)

theorem Trace.run_eq (tr : Trace C s v t) : run C t s = some v := by
  induction tr with
  | done => rfl
  | step _ one _ ih => rw [run, one]; exact ih

theorem Trace.all (tr : Trace C s v t) (halt : C.step v = none) :
    ∀ {i u}, run C i s = some u → i ≤ t ∧ Safe C u := by
  induction tr with
  | done ok =>
    intro i u hi
    cases i with
    | zero => simp only [run, Option.some.injEq] at hi; exact ⟨Nat.le_refl _, hi ▸ ok⟩
    | succ i => simp [run, halt] at hi
  | step ok one _ ih =>
    intro i u hi
    cases i with
    | zero => simp only [run, Option.some.injEq] at hi; exact ⟨Nat.zero_le _, hi ▸ ok⟩
    | succ i =>
      rw [run, one] at hi
      obtain ⟨le, h⟩ := ih halt (i := i) (u := u) hi
      exact ⟨Nat.succ_le_succ le, h⟩

def Frame.data : Frame → List Nat
  | .call _ x | .join x => x

def frameWords : List Frame → Nat
  | [] => 0
  | f :: r => 4 + 2 * f.data.length + frameWords r

def State.live (s : State) : Nat :=
  24 + 2 * (s.a.length + s.b.length + s.c.length) + frameWords s.stack

/-- Number of physical words reserved, including stack links. -/
def slots (k : Nat) (p : Code) : Nat :=
  24 + 6*k + (4 + 2*k) * depth p

/-- Count labels directly, without materializing the static table. -/
def nodeCount : Code → Nat
  | .prim _ => 1
  | .seq p q | .fan p q => 1 + nodeCount p + nodeCount q
  | .cond g p q => 1 + nodeCount g + nodeCount p + nodeCount q
  | .loop body => 1 + nodeCount body

theorem labels_length (p : Code) : (labels p).length = nodeCount p := by
  induction p <;> simp [labels,nodeCount, *] <;> omega

def staticMax (k : Nat) (p : Code) :=
  max (slots k p) (max (nodeCount p) (counter p))

/-- A common word size in multiples of `n.log2 + 1`. Static labels,
literal counters and pointers also fit for short inputs. Payload writes
use the narrower `Config.width`. -/
def scale (k : Nat) (p : Code) : Nat :=
  max k ((staticMax k p).log2+1)

/-- Space in units of `n.log2 + 1` bits. -/
def space (k : Nat) (p : Code) : Nat := slots k p * scale k p

def Holds (C : Config) (a : Nat) : Prop := Fits C.n (scale C.k C.root) a

/-- The tag and payload of a PC or frame have a fixed layout. A PC tag
is one of enter, return, reverse, drain, pick, skip or clear. The option
bit of reverse and drain may be included in the tag. -/
def Address (C : Config) (p : Code) : Prop :=
  ∃ i, Holds C i ∧ (labels C.root)[i]? = some p

/-- All data cells in the three active stacks and the suspended frames. -/
def Data (s : State) (xs : List Nat) : Prop :=
  xs = s.a ∨ xs = s.b ∨ xs = s.c ∨ ∃ f ∈ s.stack, xs = f.data

/-- A complete storage certificate. The array of labels belongs to the
fixed program. `label` bounds all its references, `small` covers return
and data links, the free-list head, tags and literal counters. -/
structure Stored (C : Config) (s : State) (budget : Nat) : Prop where
  safe : Safe C s
  cells : s.live ≤ slots C.k C.root
  total : s.live * scale C.k C.root ≤ budget
  payload : ∀ xs, Data s xs → ∀ a ∈ xs, Holds C a
  label : ∀ p, Label C p → Address C p
  small : ∀ a, a ≤ slots C.k C.root ∨ a ≤ counter C.root ∨ a ≤ 9 → Holds C a
  length : Holds C C.n
  width : Holds C C.width

private theorem Frame.bound {f : Frame} (h : Frame.Valid C f) : Bound C.n C.k f.data := by
  cases f with
  | call p x => exact h.2
  | join x => exact h

private theorem stack_words (h : ∀ f ∈ r, Frame.Valid C f) :
    frameWords r ≤ (4 + 2*C.k) * r.length := by
  induction r with
  | nil => simp [frameWords]
  | cons f r ih =>
    have head := (Frame.bound (h f (.head _))).1
    have tail := ih (fun g m => h g (.tail _ m))
    rw [frameWords, List.length_cons, Nat.mul_succ]
    omega

theorem Safe.live_le (h : Safe C s) : s.live ≤ slots C.k C.root := by
  have frames := Nat.le_trans (stack_words h.stack.2)
    (Nat.mul_le_mul_left (4 + 2*C.k) h.stack.1)
  have := h.a.1
  have := h.b.1
  have := h.c.1
  unfold State.live slots
  omega

theorem static_fits {v n k : Nat} (le : i ≤ v) (width : v.log2 + 1 ≤ k) :
    Fits n k i := by
  apply Nat.lt_of_le_of_lt le
  by_cases h : v = 0
  · subst v
    exact Nat.two_pow_pos _
  exact (Nat.log2_lt h).mp (Nat.le_trans width
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos n.log2)))

private theorem static_holds (h : i ≤ staticMax C.k C.root) : Holds C i :=
  static_fits h (Nat.le_max_right _ _)

theorem Safe.stored (h : Safe C s) : Stored C s (space C.k C.root) := by
  have ksmall : C.k ≤ scale C.k C.root := by unfold scale; omega
  have positive : 1 ≤ scale C.k C.root := by unfold scale; omega
  refine ⟨h, h.live_le, Nat.mul_le_mul_right _ h.live_le, ?_, ?_, ?_, ?_, ?_⟩
  · intro xs use a m
    have data : Bound C.n C.k xs := by
      rcases use with rfl | rfl | rfl | ⟨f, hf, rfl⟩
      · exact h.a
      · exact h.b
      · exact h.c
      · exact Frame.bound (h.stack.2 f hf)
    exact (data.2 a m).mono ksmall
  · intro p hp
    obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp hp
    rw [labels_length] at hj
    exact ⟨j, static_holds (by unfold staticMax; omega), by
      rw [List.getElem?_eq_getElem (by rw [labels_length]; exact hj), eq]⟩
  · intro a bound
    exact static_holds (by unfold staticMax slots at *; omega)
  · have base : Fits C.n 1 C.n := by
      rw [Fits, Nat.one_mul]
      by_cases zero : C.n = 0
      · rw [zero]; exact Nat.two_pow_pos _
      · exact (Nat.log2_lt zero).mp (Nat.lt_succ_self _)
    exact base.mono positive
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (C.n.log2 + 1) ksmall) Nat.lt_two_pow_self

/-- A deterministic halting run with a uniform time and space budget.
The universal clause covers every intermediate machine state and rules
out any further instructions after the reported halt. -/
structure Halts (C : Config) (x y : List Nat) (time memory : Nat) : Prop where
  terminal : C.step (finish y) = none
  execution : ∃ steps, steps ≤ time ∧ run C steps (start C.root x) = some (finish y) ∧
    ∀ i s, run C i (start C.root x) = some s → i ≤ steps ∧ Stored C s memory

theorem Halts.mono {t' b b' : Nat} (h : Halts C x y t b) (ht : t ≤ t') (hb : b ≤ b') :
    Halts C x y t' b' := by
  obtain ⟨steps, ht₀, out, all⟩ := h.execution
  refine ⟨h.terminal, steps, Nat.le_trans ht₀ ht, out, ?_⟩
  intro i s obs
  obtain ⟨hi, hs⟩ := all i s obs
  exact ⟨hi, { hs with total := Nat.le_trans hs.total hb }⟩

/-- A fixed initial state has just one possible result, independently
of the budgets used to certify it. -/
theorem Halts.unique {t' b b' : Nat} {z : List Nat}
    (h : Halts C x y t b) (g : Halts C x z t' b') : y = z := by
  obtain ⟨i, _, left, a⟩ := h.execution
  obtain ⟨j, _, right, d⟩ := g.execution
  have eq := Nat.le_antisymm (d i _ left).1 (a j _ right).1
  rw [eq, right] at left
  exact congrArg State.a (Option.some.inj left).symm

/-- The machine has no input-dependent setup. The initial argument
occupies its first stack. Upon return only the output stack is live. -/
theorem execute (h : Eval w n k p x y t) (hs : Agree same w n) :
    Halts ⟨same, n, k, p⟩ x y (factor k * t) (space k p) := by
  let C : Config := ⟨same, n, k, p⟩
  have here : Inside C p := ⟨fun _ m => m, Nat.le_refl _⟩
  have nil : Stack C [] := ⟨Nat.zero_le _, by simp⟩
  obtain ⟨steps, ht, tr⟩ := simulate (C := C) hs h nil here (by simp [C])
  have halt : C.step (finish y) = none := rfl
  refine ⟨halt, steps, ht, tr.run_eq, ?_⟩
  intro i s obs
  obtain ⟨bound, ok⟩ := tr.all halt obs
  exact ⟨bound, ok.stored⟩

/-- Both constants are chosen before the word, length, observations and
evaluation. The time bound counts actual `next` instructions. -/
theorem compile (k : Nat) (p : Code) :
    ∃ c s : Nat, ∀ {w n x y t same}, Eval w n k p x y t → Agree same w n →
      Halts ⟨same, n, k, p⟩ x y (c * t) s :=
  ⟨factor k, space k p, fun h hs => execute h hs⟩

end Leftmost.RAM.Machine

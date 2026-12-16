import RAMCandidateInterface
import RAMQuerySave

/-!
# Bounded pair tables, by rank and by value

A record occupies two consecutive words. Each tail loop either returns a
tagged result or removes the first record. Testing the first word before
and after appending a one distinguishes an empty tuple from any nonempty
tuple, including one starting with zero.
-/

namespace Leftmost.RAM.Candidate

variable {I : Type} {C : Ctx I} {v : I → List Nat} {r d H : I → Nat}
variable {xs : I → List (Nat × Nat)} {m : Nat}

def present (h : Can C v) : Test C (fun i => v i ≠ []) := by
  apply Test.congr ((h.get 0).eq ((h.append (Num.lit C 1)).get 0))
  intro i _
  cases v i <;> simp

namespace Read

abbrev State := Nat × List (Nat × Nat)

def args (x : State) := x.1 :: pairs x.2
def pre (k : Nat) (a : Tape) (x : State) := Bound a.n k (args x)
def out (_ : Tape) (x : State) := optionalPair (x.2[x.1]?)
def cost (_ : Tape) (x : State) := x.2.length
def fee (_ : Tape) (_ : State) := 0

def step (_ : Tape) (x : State) : Sum (List Nat) State :=
  match x.2 with
  | [] => .inl [0, 0, 0]
  | p :: rest =>
    if x.1 = 0 then .inl [1, p.1, p.2] else .inr (x.1-1, rest)

private theorem law (k : Nat) : Law (pre k) out cost fee step := by
  rintro a ⟨rank, (⟨⟩ | ⟨⟨d,H⟩,rest⟩)⟩ ok
  · simp [step, out, fee, cost, optionalPair]
  cases rank with
  | zero => simp [step, out, fee, cost, optionalPair]
  | succ i =>
    simp only [step, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, out, cost, fee,
      List.getElem?_cons_succ, List.length_cons, Nat.add_zero, Nat.le_refl, and_true]
    have hx : Bound a.n k ((i+1) :: d :: H :: pairs rest) := ok
    change Bound a.n k (i :: pairs rest)
    refine ⟨Nat.le_trans (by simp) hx.1, ?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | m
    · exact hx.head.down (Nat.le_succ _)
    · exact hx.tail.tail.tail.2 _ m

def impl (k : Nat) : Impl args (pre k) out cost := by
  apply Impl.loop (step := step) (fee := fee) ⟨k, fun _ _ h => h⟩ (law k)
  intro l
  let D := context args (pre k) fee l
  have rank : Num D (fun i => i.2.1) := Num.reg D 0 (fun _ => rfl)
  have data : Can D (fun i => pairs i.2.2) := (Can.input D).drop 1
  have zero := Num.lit D 0
  have one := Num.lit D 1
  have miss := zero.cons (zero.cons (zero.cons zero))
  have found := zero.cons (one.cons (data.take 2))
  have advance := one.cons ((rank.sub one).cons (data.drop 2))
  have nonempty := Can.ite (rank.eq zero) (found.on _) (advance.on _)
  apply Can.congr (Can.ite (present data) (nonempty.on _) (miss.on _))
  rintro ⟨a, rank, xs⟩ _
  cases xs with
  | nil => rfl
  | cons q rest =>
    cases rank <;> simp [step, tag, args, pairs]

end Read

/-- A rank larger than the table causes at most one iteration per
record plus the final empty-table check. -/
def read (h : Can C (fun i => pairs (xs i))) (rank : Num C r)
    (len : ∀ i, C.ok i → (xs i).length ≤ m) :
    Can C (fun i => optionalPair ((xs i)[r i]?)) := by
  have input := rank.cons h
  exact Impl.call (Read.impl input.result.limit) (fun i => (r i, xs i)) input
    input.result.bound ((Pay.lit C m).down len)

namespace Find

structure State where
  goal : Nat × Nat
  seen : Nat
  rest : List (Nat × Nat)

def args (x : State) := x.goal.1 :: x.goal.2 :: x.seen :: pairs x.rest
def pre (k : Nat) (a : Tape) (x : State) :=
  Bound a.n k (args x) ∧ Fits a.n k (x.seen + x.rest.length)
def out (_ : Tape) (x : State) :=
  optionalRank ((x.rest.idxOf? x.goal).map (x.seen + ·))
def cost (_ : Tape) (x : State) := x.rest.length
def fee (_ : Tape) (_ : State) := 0

def step (_ : Tape) (x : State) : Sum (List Nat) State :=
  match x.rest with
  | [] => .inl [0, 0]
  | p :: rest =>
    if p = x.goal then .inl [1, x.seen] else .inr ⟨x.goal, x.seen + 1, rest⟩

private theorem law (k : Nat) : Law (pre k) out cost fee step := by
  rintro a ⟨⟨d,H⟩, seen, (⟨⟩ | ⟨⟨x,y⟩,rest⟩)⟩ ok
  · simp [step, out, fee, cost, optionalRank]
  by_cases eq : (x,y) = (d,H)
  · simp [step, out, fee, cost, List.idxOf?_cons, eq, optionalRank]
  simp only [step, eq, ↓reduceIte, out, List.idxOf?_cons, beq_iff_eq,
    cost, fee, List.length_cons, Nat.add_zero, Nat.le_refl, and_true]
  have hx : Bound a.n k (d :: H :: seen :: x :: y :: pairs rest) := ok.1
  have width : Fits a.n k (seen + (rest.length + 1)) := ok.2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change Bound a.n k (d :: H :: (seen+1) :: pairs rest)
    refine ⟨Nat.le_trans (by simp) hx.1, ?_⟩
    intro z hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl | rfl | rfl | m
    · exact hx.head
    · exact hx.tail.head
    · exact width.down (by omega)
    · exact hx.tail.tail.tail.tail.tail.2 _ m
  · dsimp only
    exact width.down (by omega)
  · cases rest.idxOf? (d,H) <;> simp [Nat.add_comm, Nat.add_left_comm]

def impl (k : Nat) : Impl args (pre k) out cost := by
  apply Impl.loop (step := step) (fee := fee) ⟨k,fun _ _ h => h.1⟩ (law k)
  intro l
  let D := context args (pre k) fee l
  have d : Num D (fun i => i.2.goal.1) := Num.reg D 0 (fun _ => rfl)
  have H : Num D (fun i => i.2.goal.2) := Num.reg D 1 (fun _ => rfl)
  have seen : Num D (fun i => i.2.seen) := Num.reg D 2 (fun _ => rfl)
  have data : Can D (fun i => pairs i.2.rest) := (Can.input D).drop 3
  have zero := Num.lit D 0
  have one := Num.lit D 1
  have miss := zero.cons (zero.cons zero)
  have found := zero.cons (one.cons seen)
  have advance := one.cons (((Can.input D).take 2).append ((seen.add one).cons (data.drop 2)))
  have hit := ((data.get 0).eq d).and ((data.get 1).eq H)
  have nonempty := Can.ite hit (found.on _) (advance.on _)
  apply Can.congr (Can.ite (present data) (nonempty.on _) (miss.on _))
  rintro ⟨a, ⟨d,H⟩, seen, xs⟩ _
  cases xs with
  | nil => rfl
  | cons p rest =>
    by_cases eq : p.1 = d ∧ p.2 = H <;>
      simp [step, tag, args, pairs, Prod.ext_iff, eq, D, context]

end Find

/-- Stop at the first matching head. The index of a duplicate therefore
agrees with `List.idxOf?`. -/
def find (h : Can C (fun i => pairs (xs i))) (first : Num C d) (last : Num C H)
    (len : ∀ i, C.ok i → (xs i).length ≤ m) :
    Can C (fun i => optionalRank ((xs i).idxOf? (d i, H i))) := by
  have input := (first.cons (last.cons (Num.lit C 0))).append h
  let k := max input.result.limit (m.log2+1)
  have prog := Impl.call (Find.impl k) (C := C)
    (fun i => ⟨(d i, H i), 0, xs i⟩) input
    (fun i hi => ⟨(input.result.bound i hi).mono (Nat.le_max_left _ _),
      ((Fits.lit _ m).down (by simpa using len i hi)).mono (Nat.le_max_right _ _)⟩)
    ((Pay.lit C m).down len)
  apply prog.congr
  intro i _
  simp [Find.out]

end Leftmost.RAM.Candidate

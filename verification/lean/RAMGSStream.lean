import RAMGSLoops

/-!
# Pattern preprocessing and streaming transitions

The fees of these two loops charge only the nested comparisons and
root searches that a transition executes. No work or occurrence log
needs to be stored by the program.
-/

namespace Leftmost.RAM.GSImpl

open GS Window PrimitiveOps

def splitArgs (v : Split) := [v.cut,v.scope.root,v.scope.extent]

private theorem spend {paid new total fee : Nat} (h : new ≤ total)
    (eq : paid + fee + 1 = new) : total - new + fee + 1 ≤ total - paid := by omega

structure Prep where
  q : Query
  u : Nat
  k : Nat
  paid : Nat
  fuel : Nat

namespace Prep

def args (x : Prep) := [x.q.p,x.q.h,x.u,x.k,x.fuel]

def pre (a : Tape) (x : Prep) :=
  ValidFrame a x.q (.prep x.u x.k x.paid x.fuel)

def run (a : Tape) (x : Prep) := parseLoop a.w x.q.p x.q.h x.u x.k x.paid x.fuel
def out (a : Tape) (x : Prep) := splitArgs (run a x).value
def pot (a : Tape) (x : Prep) := (run a x).work - x.paid

def first (a : Tape) (x : Prep) := front a.w (x.q.p+x.u) (x.q.h-x.u)
def second (a : Tape) (x : Prep) := roots a.w (x.q.p+x.u) (x.q.h-x.u) (first a x).value

def fee (a : Tape) (x : Prep) :=
  if x.fuel = 0 then 0
  else
    let b := first a x
    if b.value.root = 0 then b.work
    else if b.value.root < x.k then b.work
    else b.work + (second a x).work

def step (a : Tape) (x : Prep) : Sum (List Nat) Prep :=
  if x.fuel = 0 then .inl [x.u,0,0]
  else
    let b := first a x
    let done := Sum.inl (splitArgs ⟨x.u,b.value⟩)
    let t := x.paid+b.work+1
    let u := x.u+strip b.value
    if b.value.root = 0 then done
    else if b.value.root < x.k then
      .inr { x with u, paid := t, fuel := x.fuel-1 }
    else
      let z := second a x
      if z.value = 0 then done
      else .inr { x with u, k := z.value, paid := t+z.work, fuel := x.fuel-1 }

def bounded : {k : Nat // ∀ a x, pre a x → Bound a.n k (args x)} := by
  refine ⟨13, fun a x h => ValidFrame.bound h (by simp [args]) ?_⟩
  simp [args, Frame.registers]

theorem work (a : Tape) (p len u k paid f : Nat) :
    paid ≤ (parseLoop a.w p len u k paid f).work := by
  induction f generalizing u k paid with
  | zero => simp [parseLoop]
  | succ f ih =>
    rw [parseLoop]
    dsimp only
    split
    · dsimp only
      omega
    split
    · exact Nat.le_trans (by exact Nat.le_succ_of_le (Nat.le_add_right paid _)) (ih _ _ _)
    split
    · dsimp only
      omega
    · exact Nat.le_trans (Nat.le_trans (Nat.le_succ_of_le (Nat.le_add_right paid _))
        (Nat.le_add_right _ _)) (ih _ _ _)

theorem law : Law pre out pot fee step := by
  rintro a ⟨q,u,k,paid,_|f⟩ h
  · simp [step, fee, out, pot, run, parseLoop, splitArgs]
  simp only [step, fee, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, out, pot, run,
    parseLoop, second, first]
  let b := front a.w (q.p+u) (q.h-u)
  by_cases zero : b.value.root = 0
  · dsimp only [b] at zero
    simp only [zero, ↓reduceIte, true_and]
    omega
  have nz := zero
  dsimp only [b] at zero
  simp only [zero, ↓reduceIte]
  by_cases small : b.value.root < k
  · have lt := small
    dsimp only [b] at small
    simp only [small, ↓reduceIte, true_and]
    exact ⟨⟨h.1, h.2.short rfl nz lt⟩, spend (work a _ _ _ _ _ _) rfl⟩
  have large := Nat.le_of_not_lt small
  dsimp only [b] at small
  simp only [small, ↓reduceIte]
  by_cases absent : (roots a.w (q.p+u) (q.h-u) b.value).value = 0
  · dsimp only [b] at absent
    simp only [absent, ↓reduceIte, true_and]
    omega
  · have present := absent
    dsimp only [b] at absent
    simp only [absent, ↓reduceIte, true_and]
    exact ⟨⟨h.1, h.2.longer rfl nz large rfl present⟩, spend (work a _ _ _ _ _ _) (by omega)⟩

end Prep

structure Scan where
  q : Query
  v : Split
  cur : Cursor
  acc : Summary
  paid : Nat
  fuel : Nat

namespace Scan

def args (x : Scan) := [x.q.p,x.q.h,x.q.hi] ++ splitArgs x.v ++
  [x.cur.start,x.cur.kept,x.fuel] ++ summary x.acc

def pre (a : Tape) (x : Scan) :=
  ValidFrame a x.q (.scan x.v x.cur x.acc x.paid x.fuel)

def run (a : Tape) (x : Scan) :=
  streamLoop a.w x.q.p x.q.h x.q.hi x.v pushHit x.cur x.acc x.paid x.fuel
def out (a : Tape) (x : Scan) := summary (run a x).value
def pot (a : Tape) (x : Scan) := (run a x).work - x.paid

def active (x : Scan) := x.fuel ≠ 0 ∧ x.cur.start < x.q.hi
instance (x : Scan) : Decidable (active x) := by unfold active; infer_instance

def go (a : Tape) (x : Scan) := advance a.w x.q.p x.q.h x.v x.cur
def fee (a : Tape) (x : Scan) := if active x then (go a x).work - 1 else 0

def step (a : Tape) (x : Scan) : Sum (List Nat) Scan :=
  if active x then
    let r := go a x
    .inr { x with
      cur := r.value.next
      acc := if r.value.hit then pushHit x.acc x.cur.start else x.acc
      paid := x.paid+r.work
      fuel := x.fuel-1 }
  else .inl (summary x.acc)

def bounded : {k : Nat // ∀ a x, pre a x → Bound a.n k (args x)} := by
  refine ⟨13, fun a x h => ValidFrame.bound h ?_ ?_⟩
  · cases hw : x.acc <;> simp [args, hw, splitArgs, summary]
  · cases hw : x.acc <;> simp [args, hw, splitArgs, summary, Frame.registers]

theorem work (a : Tape) (p len hi : Nat) (v : Split) (c : Cursor)
    (acc : Summary) (paid f : Nat) :
    paid ≤ (streamLoop a.w p len hi v pushHit c acc paid f).work := by
  induction f generalizing c acc paid with
  | zero => simp [streamLoop]
  | succ f ih =>
    rw [streamLoop]
    split
    · exact Nat.le_trans (Nat.le_add_right paid _) (ih _ _ _)
    · exact Nat.le_succ _

theorem law : Law pre out pot fee step := by
  rintro a ⟨q,v,c,acc,paid,_|f⟩ h
  · simp [step, fee, active, out, pot, run, streamLoop]
  simp only [step, fee, active, Nat.succ_ne_zero, ne_eq, not_false_eq_true, true_and,
    Nat.add_sub_cancel, out, pot, run, streamLoop, go]
  by_cases inside : c.start < q.hi
  · simp only [inside, ↓reduceIte]
    refine ⟨⟨h.1, h.2.advance inside rfl⟩, rfl, spend (work a _ _ _ _ _ _ _ _) ?_⟩
    simp [advance, Nat.add_assoc]
  · simp [inside]

end Scan

end Leftmost.RAM.GSImpl

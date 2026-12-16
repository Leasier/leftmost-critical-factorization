import RAMGSInterface

/-!
# Transitions for the exact matching loops

A proof index carries the original query and accumulated work. These
ghost fields connect each transition to `GS.Reach`. The actual register
vectors omit the counters and retain only the query fields read by each
loop. Each potential is the work still to be done. The fee accounts for
calls to nested loops during one transition.
-/

namespace Leftmost.RAM.GSImpl

open GS Window PrimitiveOps

structure Query where
  p : Nat
  h : Nat
  lo : Nat
  hi : Nat

structure ValidFrame (a : Tape) (q : Query) (f : Frame) : Prop where
  ok : TimedScan.QueryFits a.w a.n q.p q.h q.lo q.hi
  run : Reach a.w q.p q.h q.lo q.hi f

/-- The largest vector, for the text scan, uses thirteen registers. -/
theorem ValidFrame.bound {a : Tape} {q : Query} {f : Frame} (h : ValidFrame a q f)
    {xs : List Nat} (len : xs.length ≤ 13)
    (sub : ∀ x ∈ xs, x ∈ [0,1,2,q.p,q.h,q.hi] ++ f.registers) :
    Bound a.n 13 xs := by
  refine ⟨len, fun x hx => ?_⟩
  have mem := sub x hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  have tiny : ∀ j, j ≤ 2 → Fits a.n 13 j := fun j small =>
    Nat.lt_of_lt_of_le (show j < 2^13 by omega) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases mem with (rfl|rfl|rfl|rfl|rfl|rfl)|reg
  · exact tiny _ (by decide)
  · exact tiny _ (by decide)
  · exact tiny _ (by decide)
  · exact Fits.mono (k := 1) h.ok.2.1 (by decide)
  · exact Fits.mono (k := 1) h.ok.2.2.1 (by decide)
  · exact Fits.mono (k := 2) h.ok.2.2.2.2.1 (by decide)
  · exact Fits.mono (k := 9) ((h.ok.storage a.pos h.run).2 x reg) (by decide)

structure Cmp where
  q : Query
  left : Nat
  right : Nat
  i : Nat
  paid : Nat
  fuel : Nat

namespace Cmp

def args (x : Cmp) := [x.left,x.right,x.i,x.fuel]

def pre (a : Tape) (x : Cmp) :=
  ValidFrame a x.q (.cmp x.left x.right x.i x.paid x.fuel)

def run (a : Tape) (x : Cmp) := commonLoop a.w x.left x.right x.i x.paid x.fuel
def out (a : Tape) (x : Cmp) := [(run a x).value]
def pot (a : Tape) (x : Cmp) := (run a x).work - x.paid

def step (a : Tape) (x : Cmp) : Sum (List Nat) Cmp :=
  if x.fuel = 0 then .inl [x.i]
  else if a.w (x.left+x.i) = a.w (x.right+x.i) then
    .inr { x with i := x.i+1, paid := x.paid+1, fuel := x.fuel-1 }
  else .inl [x.i]

def bounded : {k : Nat // ∀ a x, pre a x → Bound a.n k (args x)} := by
  refine ⟨13, fun a x h => ValidFrame.bound h (by simp [args]) ?_⟩
  simp [args, Frame.registers]

theorem work (a : Tape) (l r i paid f : Nat) :
    paid ≤ (commonLoop a.w l r i paid f).work := by
  induction f generalizing i paid with
  | zero => simp [commonLoop]
  | succ f ih =>
    rw [commonLoop]
    split
    · exact Nat.le_trans (Nat.le_succ paid) (ih _ _)
    · exact Nat.le_succ _

theorem law : Law pre out pot (fun _ _ => 0) step := by
  rintro a ⟨q,l,r,i,paid,_|f⟩ h
  · simp [step, out, pot, run, commonLoop]
  simp only [step, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, out, pot, run, commonLoop]
  by_cases same : a.w (l+i) = a.w (r+i)
  · simp only [same, ↓reduceIte]
    refine ⟨⟨h.1, h.2.compare same⟩, trivial, ?_⟩
    have := work a l r (i+1) (paid+1) f
    omega
  · simp [same]

end Cmp

structure Root where
  q : Query
  start : Nat
  len : Nat
  s : Scope
  d : Nat
  m : Nat
  paid : Nat
  fuel : Nat

namespace Root

def args (x : Root) := [x.start,x.len,x.s.root,x.s.extent,x.d,x.m,x.fuel]

def pre (a : Tape) (x : Root) :=
  ValidFrame a x.q (.root x.start x.len x.s x.d x.m x.paid x.fuel)

def run (a : Tape) (x : Root) := rootsLoop a.w x.start x.len x.s x.d x.m x.paid x.fuel
def out (a : Tape) (x : Root) := [(run a x).value]
def pot (a : Tape) (x : Root) := (run a x).work - x.paid

def active (x : Root) := x.fuel ≠ 0 ∧ 4*x.d ≤ x.len
instance (x : Root) : Decidable (active x) := by unfold active; infer_instance

def cmp (a : Tape) (x : Root) := common a.w x.start (x.start+x.d) (3*x.d) x.m

def fee (a : Tape) (x : Root) := if active x then (cmp a x).work else 0

def step (a : Tape) (x : Root) : Sum (List Nat) Root :=
  if active x then
    let l := cmp a x
    if l.value = 3*x.d then .inl [x.d]
    else
      let t := move x.s l.value
      .inr { x with d := x.d+t.step, m := t.keep, paid := x.paid+l.work+1, fuel := x.fuel-1 }
  else .inl [0]

def bounded : {k : Nat // ∀ a x, pre a x → Bound a.n k (args x)} := by
  refine ⟨13, fun a x h => ValidFrame.bound h (by simp [args]) ?_⟩
  simp [args, Frame.registers]

theorem work (a : Tape) (b n : Nat) (s : Scope) (d m paid f : Nat) :
    paid ≤ (rootsLoop a.w b n s d m paid f).work := by
  induction f generalizing d m paid with
  | zero => simp [rootsLoop]
  | succ f ih =>
    rw [rootsLoop]
    split
    · dsimp only
      split
      · dsimp only
        omega
      · exact Nat.le_trans (by exact Nat.le_succ_of_le (Nat.le_add_right paid _)) (ih _ _ _)
    · exact Nat.le_succ _

theorem law : Law pre out pot fee step := by
  rintro a ⟨q,b,n,s,d,m,paid,_|f⟩ h
  · simp [step, active, fee, out, pot, run, rootsLoop]
  simp only [step, fee, active, Nat.succ_ne_zero, ne_eq, not_false_eq_true, true_and,
    Nat.add_sub_cancel, out, pot, run, rootsLoop, cmp]
  by_cases fit : 4*d ≤ n
  · simp only [fit, ↓reduceIte]
    by_cases hit : (common a.w b (b+d) (3*d) m).value = 3*d
    · simp only [hit, ↓reduceIte]
      refine ⟨trivial, ?_⟩
      omega
    · simp only [hit, ↓reduceIte]
      refine ⟨⟨h.1, h.2.miss fit rfl hit⟩, trivial, ?_⟩
      let l := common a.w b (b+d) (3*d) m
      have := work a b n s (d+(move s l.value).step) (move s l.value).keep
        (paid+l.work+1) f
      dsimp only [l] at this
      omega
  · simp [fit]

end Root

end Leftmost.RAM.GSImpl

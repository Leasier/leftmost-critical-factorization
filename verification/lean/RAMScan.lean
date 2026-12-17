import RAMTransition
import RAMQuerySave

/-!
# The complete scan loop

Neither fuel, the answer `r` nor a trace occurs in the input registers.
The potential is twice the unpaid prefix-sum difference plus the global
period for the final local query. A nonterminal iteration uses one extra
unit to take its back edge.
-/
namespace Leftmost.RAM.Scan

open Amortized PrimitiveOps TimedScan

structure Frame where
  n : Nat
  p : Nat
  r : Nat
  st : State

def args (x : Frame) := [x.n,x.p,x.p.log2+1,x.st.cut,x.st.table]

structure Valid (a : Tape) (x : Frame) : Prop where
  size : x.n = a.n
  problem : Problem a.w x.n x.p x.r
  inv : Invariant a.w x.n x.p x.r x.st
  path : ∃ fuel, Follows a.w x.n x.p (weightAt a.w x.n x.p) (successor a.w x.n x.p)
    x.r fuel x.st

def spent (a : Tape) (x : Frame) (cut : Nat) :=
  scanUnits (weightAt a.w x.n x.p) (successor a.w x.n x.p) cut (x.p.log2+1)

def pot (a : Tape) (x : Frame) :=
  2 * (spent a x x.r - spent a x x.st.cut) + x.p

def weight (a : Tape) (x : Frame) := mu a.w x.n x.st.cut

def job (a : Tape) (x : Frame) : Move.Job := ⟨x.n,x.p,x.r,x.st,weight a x⟩

def fee (a : Tape) (x : Frame) :=
  if weight a x = x.p then x.p else Move.cost a (job a x)

def out (_ : Tape) (x : Frame) := [x.r]

def next (a : Tape) (x : Frame) : Frame :=
  {x with st := Leftmost.step a.w x.n x.p x.st.cut x.st.table (weight a x)}

def step (a : Tape) (x : Frame) : Sum (List Nat) Frame :=
  if weight a x = x.p then .inl [x.st.cut] else .inr (next a x)

variable {a : Tape} {x : Frame}

theorem Valid.cut (h : Valid a x) : x.st.cut ≤ x.n := by
  obtain ⟨_,rp,pn⟩ := h.problem.range
  have := h.inv.bound
  omega

def bounded : {k : Nat // ∀ a x, Valid a x → Bound a.n k (args x)} := by
  refine ⟨240,fun a x h => ⟨by change 5 ≤ 240; decide,?_⟩⟩
  have pn := h.problem.period.1.2.1
  have n := Fits.size a.n
  have ns := n.down (Nat.le_of_eq h.size)
  have p := ns.down pn
  have levels := (p.down (Nat.log2_le_self _)).add (Fits.lit a.n 1)
  have t := Fits.table h.problem.period.1.1 (Nat.le_trans pn (Nat.le_of_eq h.size)) h.inv.space
  intro z hz
  simp [args] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact ns.mono (by decide)
  · exact p.mono (by decide)
  · exact levels.mono (by decide)
  · exact (ns.down h.cut).mono (by decide)
  · exact t

theorem Valid.transition (h : Valid a x) (diff : weight a x ≠ x.p) : Move.Valid a (job a x) := by
  have ne : x.st.cut ≠ x.r := by
    intro e
    exact diff (by rw [weight,e,h.problem.answer])
  exact ⟨h.size,h.problem,h.inv,Nat.lt_of_le_of_ne h.inv.bound ne,
    mu_spec a.w h.problem.positive x.st.cut⟩

theorem Valid.stop (h : Valid a x) (eq : weight a x = x.p) : x.st.cut = x.r := by
  obtain ⟨_,path⟩ := h.path
  cases path with
  | stop endCut _ => exact endCut
  | move _ diff _ _ _ _ => exact False.elim (diff eq)

private theorem pay_visit {w next : Nat → Nat} {i j m d : Nat}
    (inc : i < next i) (eq : next i = j) (wd : d = max 1 (w i)) :
    scanUnits w next i m + stepUnits d (j-i) (changes i j m) ≤ scanUnits w next j m := by
  subst d j
  exact total_mono (fun z => stepUnits (max 1 (w z)) (next z-z) (changes z (next z) m))
    (l := i+1) (u := next i) inc

theorem Valid.more (h : Valid a x) (diff : weight a x ≠ x.p) :
    Valid a (next a x) ∧ spent a x x.st.cut + Move.cost a (job a x) ≤
      spent a x (next a x).st.cut := by
  have move := h.transition diff
  have inv := (step_correct h.problem h.inv move.before move.least).2.1
  obtain ⟨_,path⟩ := h.path
  cases path with
  | stop _ eq => exact False.elim (diff eq)
  | move _ _ succ inc wd rest =>
    exact ⟨⟨h.size,h.problem,inv,⟨_,rest⟩⟩,pay_visit (m := x.p.log2+1) inc succ wd⟩

theorem law : Law Valid out pot fee step := by
  intro a x hx
  by_cases eq : weight a x = x.p
  · simp only [step,fee,ite_eq_left eq,out,pot]
    exact ⟨congrArg (fun c => [c]) (hx.stop eq),Nat.le_add_left _ _⟩
  · obtain ⟨hy,paid⟩ := hx.more eq
    have bound : spent a x (next a x).st.cut ≤ spent a x x.r := total_mono _ hy.inv.bound
    have one : 1 ≤ Move.cost a (job a x) := by unfold Move.cost stepUnits; omega
    simp only [step,fee,ite_eq_right eq]
    refine ⟨hy,rfl,?_⟩
    change 2 * (spent a x x.r - spent a x (next a x).st.cut) + x.p +
        Move.cost a (job a x) + 1 ≤ 2 * (spent a x x.r - spent a x x.st.cut) + x.p
    omega

theorem Valid.budget (h : Valid a x) : pot a x ≤ 5239 * a.n := by
  have pr := h.problem
  obtain ⟨_,rp,pn⟩ := pr.range
  have total : spent a x x.r ≤ 2560*x.p + 59*x.r :=
    pr.trace.work_le pr.moves pr.weight_bound _
  have := h.size
  unfold pot
  omega

theorem Valid.local_work (h : Valid a x) :
    (localPeriod a.w x.n x.p x.st.cut).work ≤ 54 * (fee a x + 1) := by
  apply Nat.le_trans (localPeriod_work h.problem.period h.cut)
  apply Nat.mul_le_mul_left
  change weight a x ≤ _
  unfold fee
  split
  · omega
  · exact Nat.le_succ_of_le (Move.cost_weight a (job a x))

def body (localQuery : LocalPeriodImpl) (move : Impl Move.args Move.Valid Move.out Move.cost) :
    Impl args Valid (fun a x => tag args (step a x)) fee := by
  intro k
  apply Can.frame (context args Valid fee k) 5 (fun _ => rfl)
  let C := (context args Valid fee k).frame 5 (fun _ => rfl)
  have n : Num C (fun i => i.2.n) := Num.reg C 0 (fun _ => rfl)
  have p : Num C (fun i => i.2.p) := Num.reg C 1 (fun _ => rfl)
  have levels : Num C (fun i => i.2.p.log2+1) := Num.reg C 2 (fun _ => rfl)
  have cut : Num C (fun i => i.2.st.cut) := Num.reg C 3 (fun _ => rfl)
  have bits : Num C (fun i => i.2.st.table) := Num.reg C 4 (fun _ => rfl)
  have ok (i) (hi : C.ok i) : Valid i.1 i.2 := hi.1
  have ns (i) (hi : C.ok i) : Fits i.1.n 1 i.2.n :=
    (Fits.size _).down (Nat.le_of_eq (ok i hi).size)
  have n := n.narrow ns
  have p := p.narrow (fun i hi => (ns i hi).down (ok i hi).problem.period.1.2.1)
  have cut := cut.narrow (fun i hi => (ns i hi).down (ok i hi).cut)
  have levels := levels.narrow (fun i hi =>
    ((ns i hi).down (Nat.le_trans (Nat.log2_le_self _)
      (ok i hi).problem.period.1.2.1)).add (Fits.lit _ 1))
  have query : Num C (fun i => (localPeriod i.1.w i.2.n i.2.p i.2.st.cut).value) := by
    refine Impl.call localQuery (C := C) (fun i => (i.2.n,i.2.p,i.2.st.cut))
      (n.cons (p.cons cut)) ?_ ⟨54, fun i hi => (ok i hi).local_work⟩
    intro i hi
    have h := ok i hi
    dsimp only [C,Ctx.frame,context]
    rw [← h.size]
    exact ⟨rfl,h.problem.period,h.cut⟩
  have d : Num C (fun i => weight i.1 i.2) :=
    query.congr (fun i hi => localPeriod_eq (ok i hi).problem.period (ok i hi).cut)
  have d := d.narrow (fun i hi => (ns i hi).down (Nat.le_trans
    ((mu_spec i.1.w (ok i hi).problem.positive i.2.st.cut).2 _
      ((ok i hi).problem.period.1.localAt _)) (ok i hi).problem.period.1.2.1))
  refine Num.save d ?_
  intro D value prior
  let diff := fun i : Tape × Frame => weight i.1 i.2 ≠ i.2.p
  have reg := (prior n).cons ((prior levels).cons ((prior cut).cons ((prior bits).cons value)))
  have advance := move.call (C := D.on diff) (fun i => job i.1 i.2) (reg.on diff)
    (fun i hi => (ok i hi.1).transition hi.2)
    (Pay.of_le (fun i hi => by
      change Move.cost i.1 (job i.1 i.2) ≤ fee i.1 i.2
      rw [fee,ite_eq_right hi.2]
      exact Nat.le_refl _))
  have done := (Num.lit D 0).cons (prior cut)
  have header := (Num.lit D 1).cons ((prior n).cons ((prior p).cons (prior levels)))
  have more := (header.on diff).append advance
  apply Can.congr (Can.ite (value.eq (prior p)) (done.on _) more)
  intro i _
  simp only [step]
  split <;> rfl

def impl (localQuery : LocalPeriodImpl) (move : Impl Move.args Move.Valid Move.out Move.cost) :
    Impl args Valid out pot :=
  Impl.loop bounded law (body localQuery move)

end Leftmost.RAM.Scan

import RAMAdvance
import Execution

/-!
# One nonterminal iteration

Only the length, the precomputed number of levels, the current state and
the local period are read. The first critical cut `r` indexes the proof,
and does not occur in the register tuple.
-/

namespace Leftmost.RAM

open Amortized

theorem Fits.table {n p t : Nat} (hp : 0 < p) (pn : p ≤ n) (h : t < 2^(30*capacity p)) :
    Fits n 240 t := by
  have := log2_mono hp pn
  exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by unfold capacity; omega))

def Num.extend (ext : ExtendImpl) {I : Type} {C : Ctx I} {n pos d : I → Nat}
    (size : Num C n) (cut : Num C pos) (weight : Num C d)
    (ok : ∀ i, C.ok i → n i = (C.a i).n ∧ pos i + d i ≤ (C.a i).n)
    (pay : Pay C (fun i => Leftmost.extend (C.a i).w (n i) (pos i) (d i) - pos i)) :
    Num C (fun i => Leftmost.extend (C.a i).w (n i) (pos i) (d i)) :=
  Impl.call ext (C := C) (fun i => (n i,pos i,d i)) (size.cons (cut.cons weight)) ok pay

def Num.grid (grid : GridImpl) {I : Type} {C : Ctx I} {pos q levels : I → Nat}
    (cut : Num C pos) (dest : Num C q) (height : Num C levels)
    (pay : Pay C (fun i => changes (pos i) (q i) (levels i))) :
    Num C (fun i => changes (pos i) (q i) (levels i)) :=
  Impl.call grid (C := C) (fun i => (pos i,q i,levels i)) (cut.cons (dest.cons height))
    (fun _ _ => trivial) pay

namespace Move

structure Job where
  n : Nat
  p : Nat
  r : Nat
  st : State
  d : Nat

def args (x : Job) := [x.n,x.p.log2+1,x.st.cut,x.st.table,x.d]

structure Valid (a : Tape) (x : Job) : Prop where
  size : x.n = a.n
  problem : Problem a.w x.n x.p x.r
  inv : Invariant a.w x.n x.p x.r x.st
  before : x.st.cut < x.r
  least : Least (Local a.w x.n x.st.cut) x.d

def dest (a : Tape) (x : Job) :=
  advance a.w x.n x.st.cut x.d (extend a.w x.n x.st.cut x.d) (readSlot x.st.table)

def update (a : Tape) (x : Job) : Refresh :=
  let H := extend a.w x.n x.st.cut x.d
  let src := source a.w x.n x.st.cut x.d (readSlot x.st.table)
  let q := dest a x
  ⟨x.st.table,x.st.cut,q,x.d,pushPending a.w x.n x.d H,
    install a.w x.n x.st.cut x.d H q src,updateSize x.p x.st.cut x.d q⟩

def cost (a : Tape) (x : Job) :=
  stepUnits x.d (dest a x-x.st.cut) (changes x.st.cut (dest a x) (x.p.log2+1))

def out (a : Tape) (x : Job) :=
  let y := step a.w x.n x.p x.st.cut x.st.table x.d
  [y.cut,y.table]

variable {a : Tape} {x : Job}

theorem Valid.room (h : Valid a x) : x.st.cut+x.d ≤ a.n := by
  rw [← h.size]
  exact Nat.le_of_lt (h.problem.before h.inv.start h.before h.least).2.2

theorem Valid.weight (h : Valid a x) : 0 < x.d ∧ x.d ≤ a.n :=
  ⟨h.least.1.1,Nat.le_trans (Nat.le_add_left _ _) h.room⟩

theorem Valid.bits (h : Valid a x) : Fits a.n 240 x.st.table :=
  Fits.table h.problem.period.1.1 (h.size ▸ h.problem.period.1.2.1) h.inv.space

theorem Valid.ends (h : Valid a x) :
    extend a.w x.n x.st.cut x.d ≤ a.n ∧ dest a x ≤ a.n := by
  have adv := h.problem.advance h.inv.start h.before h.inv.records h.least rfl rfl
  have lt := (h.problem.before h.inv.start h.before h.least).1
  have le : dest a x ≤ x.r :=
    adv.not_past h.inv.bound (by rw [h.problem.answer]; exact lt)
  have := h.problem.range
  have : extend a.w x.n x.st.cut x.d ≤ dest a x := Nat.le_add_right _ _
  rw [← h.size]
  omega

theorem Valid.refresh (h : Valid a x) : Refresh.pre a (update a x) := by
  obtain ⟨dp,_,_⟩ := h.problem.before h.inv.start h.before h.least
  have pn := h.problem.period.1.2.1
  rw [h.size] at pn
  have cp : capacity x.p ≤ capacity a.n :=
    Nat.mul_le_mul_left _ (Nat.succ_le_succ (log2_mono h.problem.period.1.1 pn))
  have adv := h.problem.advance h.inv.start h.before h.inv.records h.least rfl rfl
  refine ⟨Nat.lt_of_lt_of_le h.inv.space (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ cp)),?_,fun b _ => (h.inv.records.update adv).valid b⟩
  change updateSize x.p x.st.cut x.d (dest a x) ≤ capacity a.n
  have low := bucket_lt_capacity h.least.1.1 (Nat.le_of_lt dp)
  have high := changes_le_scales x.st.cut (dest a x) (x.p.log2+1)
  unfold capacity updateSize at *
  omega

theorem cost_left (a : Tape) (x : Job) :
    extend a.w x.n x.st.cut x.d - x.st.cut ≤ cost a x := by
  have le : extend a.w x.n x.st.cut x.d ≤ dest a x := Nat.le_add_right _ _
  unfold cost stepUnits
  omega

theorem cost_size (a : Tape) (x : Job) : (update a x).size ≤ cost a x := by
  change updateSize x.p x.st.cut x.d (dest a x) ≤ cost a x
  unfold cost stepUnits updateSize
  omega

theorem cost_grid (a : Tape) (x : Job) :
    changes x.st.cut (dest a x) (x.p.log2+1) ≤ cost a x := by
  unfold cost stepUnits
  omega

theorem cost_weight (a : Tape) (x : Job) : x.d ≤ cost a x := by
  unfold cost stepUnits
  omega

def impl (ext : ExtendImpl) (read : ReadPairImpl) (rank : RankCallImpl)
    (grid : GridImpl) (pack : RefreshImpl) : Impl args Valid out cost := by
  intro k
  apply Can.frame (context args Valid cost k) 5 (fun _ => rfl)
  let C := (context args Valid cost k).frame 5 (fun _ => rfl)
  have n : Num C (fun i => i.2.n) := Num.reg C 0 (fun _ => rfl)
  have levels : Num C (fun i => i.2.p.log2+1) := Num.reg C 1 (fun _ => rfl)
  have cut : Num C (fun i => i.2.st.cut) := Num.reg C 2 (fun _ => rfl)
  have bits : Num C (fun i => i.2.st.table) := Num.reg C 3 (fun _ => rfl)
  have d : Num C (fun i => i.2.d) := Num.reg C 4 (fun _ => rfl)
  have ok (i) (hi : C.ok i) : Valid i.1 i.2 := hi.1
  have hn (i) (hi : C.ok i) := (ok i hi).size
  have hd (i) (hi : C.ok i) := (ok i hi).weight
  have n := n.narrow (fun i hi => (Fits.size i.1.n).down (Nat.le_of_eq (hn i hi)))
  have cut := cut.narrow (fun i hi =>
    (Fits.size i.1.n).down (Nat.le_trans (Nat.le_add_right _ _) (ok i hi).room))
  have d := d.narrow (fun i hi => (Fits.size i.1.n).down (hd i hi).2)
  have levels := levels.narrow (k := 2) (fun i hi => by
    have p := (ok i hi).problem.period.1.2.1
    rw [hn i hi] at p
    exact ((Fits.size i.1.n).down (Nat.le_trans (Nat.log2_le_self _) p)).add (Fits.lit _ 1))
  have pay : Pay C (fun i => i.2.d) := Pay.of_le (fun i _ => cost_weight i.1 i.2)
  have e := Num.extend ext n cut d (fun i hi => ⟨hn i hi,(ok i hi).room⟩)
    (Pay.of_le (fun i _ => cost_left i.1 i.2))
  have e := e.narrow (fun i hi => (Fits.size i.1.n).down (ok i hi).ends.1)
  refine Num.save e ?_
  intro D endpoint old
  have next : Num D (fun i => dest i.1 i.2) :=
    endpoint.add (Num.jump read (old n) (old d) endpoint (old cut) (old bits) hn hd pay)
  have next := next.narrow (fun i hi => (Fits.size i.1.n).down (ok i hi).ends.2)
  refine Num.save next ?_
  intro E q prior
  have length := prior (old n)
  have pos := prior (old cut)
  have table := prior (old bits)
  have weight := prior (old d)
  have H := prior endpoint
  have src := Can.source read length pos weight table (fun i hi => by
    have h := ok i hi
    exact ⟨h.size,Nat.le_trans (Nat.le_add_right _ _) h.room,h.weight.1,h.weight.2,h.bits⟩) pay
  have push := Can.push rank length weight H hn hd pay
  have put := Can.install rank length pos weight H q src hn (fun i hi => (hd i hi).2)
    (fun _ _ a G eq => by
      obtain ⟨_,_,hit⟩ := pick_some eq
      obtain ⟨_,lo,hi⟩ := nearEntry_iff.mp hit
      exact ⟨by omega,by omega⟩) pay
  have j := weight.bucket pay
  have changes := Num.grid grid pos q (prior (old levels)) (Pay.of_le (fun i _ => cost_grid i.1 i.2))
  have len := (j.add (Num.lit E 1)).max ((Num.lit E 8).mul changes)
  have inp : Can E (fun i => (update i.1 i.2).args) :=
    ((table.cons (pos.cons (q.cons (j.cons len)))).append push).append put
  have result := Impl.call pack (C := E) (fun i => update i.1 i.2) inp
    (fun i hi => (ok i hi).refresh) (Pay.of_le (fun i _ => cost_size i.1 i.2))
  exact q.cons result

end Move
end Leftmost.RAM

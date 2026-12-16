import RAMGSParse

/-!
# A word program for the matching scan

The comparison of the omitted prefix is guarded by a complete suffix
match. Only a four-word summary is updated after a hit. The first six
fields of the scan vector are invariant across iterations.
-/

namespace Leftmost.RAM.GSImpl.Scan

open GS Window PrimitiveOps

variable {a : Tape} {x : Scan} {I : Type} {C : Ctx I}

def rightPart (a : Tape) (x : Scan) :=
  common a.w (x.q.p+x.v.cut) (x.cur.start+x.v.cut) (x.q.h-x.v.cut) x.cur.kept

def leftPart (a : Tape) (x : Scan) := common a.w x.q.p x.cur.start x.v.cut 0

theorem live (ok : pre a x) (go : active x) :
    Reach a.w x.q.p x.q.h x.q.lo x.q.hi (.scan x.v x.cur x.acc x.paid (x.fuel-1+1)) := by
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr go.1)]
  exact ok.2

theorem right_le (a : Tape) (x : Scan) (act : active x) :
    (rightPart a x).work ≤ fee a x := by
  simp [fee, act, go, advance, rightPart]

theorem left_le (a : Tape) (x : Scan) (act : active x)
    (full : (rightPart a x).value = x.q.h-x.v.cut) :
    (leftPart a x).work ≤ fee a x := by
  unfold rightPart at full
  simp [fee, act, go, advance, complete, full, leftPart]

def hit_test (x : I → Scan)
    (p : Num C (fun i => (x i).q.p)) (n : Num C (fun i => (x i).q.h))
    (pos : Num C (fun i => (x i).cur.start)) (cut : Num C (fun i => (x i).v.cut))
    (len : Num C (fun i => (rightPart (C.a i) (x i)).value))
    (valid : ∀ i, C.ok i → pre (C.a i) (x i) ∧ active (x i))
    (paid : ∀ i, C.ok i → fee (C.a i) (x i) ≤ C.budget i) :
    Test C (fun i => (go (C.a i) (x i)).value.hit = true) := by
  apply Can.branch (len.eq (n.sub cut))
  · let D := C.on (fun i => (rightPart (C.a i) (x i)).value = (x i).q.h-(x i).v.cut)
    have l : Num D (fun i => (leftPart (C.a i) (x i)).value) :=
      common_num (C := D) (fun i => (x i).q) (p.on _) (pos.on _) (cut.on _) (Num.lit D 0)
        (by
          intro i h
          obtain ⟨ok,act⟩ := valid i h.1
          exact ⟨ok.1, (live ok act).prefixCheck act.2 h.2⟩)
        (fun i h => Nat.le_trans (left_le _ _ (valid i h.1).2 h.2) (paid i h.1))
    refine Test.congr (l.eq (cut.on _)) ?_
    intro i h
    have full := h.2
    simp only [rightPart] at full
    simp [go, advance, complete, full, leftPart]
  · refine Num.congr (Num.lit _ 0) ?_
    intro i h
    have miss := h.2
    simp only [rightPart] at miss
    simp [go, advance, complete, miss]

def push_tuple {s : I → Summary} {t : I → Nat}
    (acc : Can C (fun i => summary (s i))) (pos : Num C t) :
    Can C (fun i => summary (pushHit (s i) (t i))) := by
  have kind : Num C (fun i => (summary (s i)).headD 0) :=
    Can.congr (acc.take 1) (by intro i _; dsimp only; cases s i <;> rfl)
  have starts := acc.drop 1
  have zero := Num.lit C 0
  have one := Num.lit C 1
  have first := one.cons (pos.cons (zero.cons zero))
  have second := (Num.lit C 2).cons ((starts.take 1).append (pos.cons pos))
  have more := (Num.lit C 2).cons ((starts.take 2).append pos)
  refine Can.congr (selectTuple (kind.eq zero) first (selectTuple (kind.eq one) second more)) ?_
  intro i _
  cases s i <;> rfl

def accumulate {s : I → Summary} {t : I → Nat} {P : I → Prop} [DecidablePred P]
    (hit : Test C P) (acc : Can C (fun i => summary (s i))) (pos : Num C t) :
    Can C (fun i => summary (if P i then pushHit (s i) (t i) else s i)) := by
  refine Can.congr (selectTuple hit (push_tuple acc pos) acc) ?_
  intro i _
  split <;> rfl

def body : Impl args pre (fun a x => tag args (step a x)) fee := by
  intro k
  let C := context args pre fee k
  have p : Num C (fun i => i.2.q.p) := Num.reg C 0 (fun _ => rfl)
  have n : Num C (fun i => i.2.q.h) := Num.reg C 1 (fun _ => rfl)
  have hi : Num C (fun i => i.2.q.hi) := Num.reg C 2 (fun _ => rfl)
  have cut : Num C (fun i => i.2.v.cut) := Num.reg C 3 (fun _ => rfl)
  have pos : Num C (fun i => i.2.cur.start) := Num.reg C 6 (fun _ => rfl)
  have kept : Num C (fun i => i.2.cur.kept) := Num.reg C 7 (fun _ => rfl)
  have f : Num C (fun i => i.2.fuel) := Num.reg C 8 (fun _ => rfl)
  have acc : Can C (fun i => summary i.2.acc) := (Can.input C).drop 9
  have zero := Num.lit C 0
  have guard : Test C (fun i => active i.2) := (f.eq zero).not.and (pos.lt hi)
  apply Can.branch guard
  · let D := C.on (fun i => active i.2)
    have l : Num D (fun i => (rightPart i.1 i.2).value) :=
      common_num (C := D) (fun i => i.2.q) ((p.add cut).on _) ((pos.add cut).on _)
        ((n.sub cut).on _) (kept.on _)
        (fun _ h => ⟨h.1.1.1, (live h.1.1 h.2).suffix h.2.2⟩)
        (fun i h => right_le i.1 i.2 h.2)
    refine Can.save l 1 (fun _ => rfl) ?_
    intro E len _
    have pattern : Num E (fun i => i.2.q.p) := Num.reg E 1 (fun _ => rfl)
    have size : Num E (fun i => i.2.q.h) := Num.reg E 2 (fun _ => rfl)
    have split : Num E (fun i => i.2.v.cut) := Num.reg E 4 (fun _ => rfl)
    have root : Num E (fun i => i.2.v.scope.root) := Num.reg E 5 (fun _ => rfl)
    have extent : Num E (fun i => i.2.v.scope.extent) := Num.reg E 6 (fun _ => rfl)
    have start : Num E (fun i => i.2.cur.start) := Num.reg E 7 (fun _ => rfl)
    have fuel : Num E (fun i => i.2.fuel) := Num.reg E 9 (fun _ => rfl)
    have hit := hit_test (C := E) (fun i => i.2) pattern size start split
      len (fun _ h => ⟨h.1.1,h.2⟩) (fun _ _ => Nat.le_refl _)
    have saved : Can E (fun i => summary i.2.acc) := (Can.input E).drop 10
    have nextAcc := accumulate (s := fun i => i.2.acc) hit saved start
    have pair := move_next (s := fun i => i.2.v.scope) root extent len start
    have unchanged := ((Can.input E).drop 1).take 6
    have one := Num.lit E 1
    have rest := pair.append ((fuel.sub one).cons nextAcc)
    refine Can.congr (one.cons (unchanged.append rest)) ?_
    intro i h
    simp only [step, h.2, ↓reduceIte]
    rfl
  · refine Can.congr ((zero.cons acc).on _) ?_
    intro i h
    simp only [step, h.2, ↓reduceIte]
    rfl

def impl : Impl args pre out pot := Impl.loop bounded law body

end Leftmost.RAM.GSImpl.Scan

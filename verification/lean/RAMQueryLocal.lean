import RAMQueryLaws
import RAMQueryPieces

/-!
# Local period on the word machine

Each iteration intersects two internal windows, inspects nonempty
one-sided ranges and tests the known global period for the last class.
A successful distance is returned immediately. Only a missed scale
traverses the back edge.
-/

namespace Leftmost.RAM

open PrimitiveOps

namespace Query.LocalSearch

variable {I : Type} {C : Ctx I} {n c L H : I → Nat}

private def left_num (gs : ProbeImpl) (size : Num C n) (cut : Num C c)
    (low : Num C L) (high : Num C H)
    (valid : ∀ i, C.ok i → TimedScan.LocalRequests (C.a i).w (C.a i).n (c i) (L i) (H i))
    (pay : Pay C (fun i => (leftQuery (C.a i).w (n i) (c i) (L i) (H i)).work))
    (eq : ∀ i, C.ok i → n i = (C.a i).n) :
    Num C (fun i => (leftQuery (C.a i).w (n i) (c i) (L i) (H i)).value) := by
  have lo := low.max (cut.add (Num.lit C 1))
  have hi := high.min (size.sub cut)
  have miss := size.add (Num.lit C 1)
  let active := fun i => max (L i) (c i + 1) ≤ min (H i) (n i - c i)
  apply Num.branch (lo.le hi)
  · have words := match_words gs (Num.lit (C.on active) 0) (cut.on active)
      (lo.on active) ((hi.add (Num.lit C 1)).on active)
      (by
        intro i hx
        have h := hx.2
        unfold active at h
        dsimp only [Ctx.on]
        rw [eq i hx.1] at h ⊢
        exact (valid i hx.1).2.1 h)
      ((pay.on active).down (by
        intro i hx
        have h := hx.2
        unfold active at h
        simp only [leftQuery, h, ↓reduceIte, Ctx.on]
        omega))
    refine Can.save words 4 (fun _ => summary_length _) ?_
    intro D saved old
    refine Num.congr (best saved (old (miss.on active)) (fun _ => id) (fun _ u => u)) ?_
    intro i hx
    have h := hx.2
    unfold active at h
    simp only [leftQuery, h, ↓reduceIte, Ctx.on]
  · refine Num.congr (miss.on _) ?_
    intro i hx
    simp only [leftQuery, hx.2, ↓reduceIte]

private def right_num (gs : ProbeImpl) (size : Num C n) (cut : Num C c)
    (low : Num C L) (high : Num C H)
    (valid : ∀ i, C.ok i → TimedScan.LocalRequests (C.a i).w (C.a i).n (c i) (L i) (H i))
    (pay : Pay C (fun i => (rightQuery (C.a i).w (n i) (c i) (L i) (H i)).work))
    (eq : ∀ i, C.ok i → n i = (C.a i).n) :
    Num C (fun i => (rightQuery (C.a i).w (n i) (c i) (L i) (H i)).value) := by
  have len := size.sub cut
  have lo := low.max (len.add (Num.lit C 1))
  have hi := high.min cut
  have miss := size.add (Num.lit C 1)
  let active := fun i => max (L i) (n i - c i + 1) ≤ min (H i) (c i)
  apply Num.branch (lo.le hi)
  · have words := match_words gs (cut.on active) (len.on active)
      ((cut.sub hi).on active) (((cut.sub lo).add (Num.lit C 1)).on active)
      (by
        intro i hx
        have h := hx.2
        unfold active at h
        dsimp only [Ctx.on]
        rw [eq i hx.1] at h ⊢
        exact (valid i hx.1).2.2 h)
      ((pay.on active).down (by
        intro i hx
        have h := hx.2
        unfold active at h
        simp only [rightQuery, h, ↓reduceIte, Ctx.on]
        omega))
    refine Can.save words 4 (fun _ => summary_length _) ?_
    intro D saved old
    have c' : Num D c := old (cut.on active)
    refine Num.congr (best saved (old (miss.on active)) (fun i j => c i - j)
      (fun _ x => c'.sub x)) ?_
    intro i hx
    have h := hx.2
    unfold active at h
    simp only [rightQuery, h, ↓reduceIte, Ctx.on]
  · refine Num.congr (miss.on _) ?_
    intro i hx
    simp only [rightQuery, hx.2, ↓reduceIte]

private def query_num (gs : ProbeImpl) {p : I → Nat} (size : Num C n) (cut : Num C c)
    (period : Num C p) (low : Num C L) (high : Num C H)
    (valid : ∀ i, C.ok i → n i = (C.a i).n ∧ c i ≤ n i ∧ L i ≤ n i ∧ H i < 2 * L i)
    (pay : Pay C (fun i => (localStep (C.a i).w (n i) (c i) (p i) (L i) (H i)).work)) :
    Num C (fun i => (localStep (C.a i).w (n i) (c i) (p i) (L i) (H i)).value) := by
  have req (i : I) (hi : C.ok i) :
      TimedScan.LocalRequests (C.a i).w (C.a i).n (c i) (L i) (H i) := by
    obtain ⟨e, hc, hl, hh⟩ := valid i hi
    exact TimedScan.local_requests _ (C.a i).pos (by omega) (by omega) hh
  have a := internal_num gs size cut low high valid
    (pay.down (fun _ _ => by simp only [localStep]; omega))
  have b := left_num gs size cut low high req
    (pay.down (fun _ _ => by simp only [localStep]; omega)) (fun i h => (valid i h).1)
  have z := right_num gs size cut low high req
    (pay.down (fun _ _ => by simp only [localStep]; omega)) (fun i h => (valid i h).1)
  have guard := (low.le period).and ((period.le high).and
    ((cut.lt period).and (size.lt (cut.add period))))
  have both := Num.ite guard (period.on _) ((size.add (Num.lit C 1)).on _)
  exact (a.min b).min (z.min both)

private def body (gs : ProbeImpl) :
    Impl args pre (fun a s => tag args (step a s)) fee := by
  intro k
  let C := context args pre fee k
  have n : Num C (fun i => i.2.n) := Num.reg C 0 (fun _ => rfl)
  have p : Num C (fun i => i.2.p) := Num.reg C 1 (fun _ => rfl)
  have c : Num C (fun i => i.2.c) := Num.reg C 2 (fun _ => rfl)
  have L : Num C (fun i => i.2.L) := Num.reg C 3 (fun _ => rfl)
  have twice := (Num.lit C 2).mul L
  have high := (twice.sub (Num.lit C 1)).min n
  have q := query_num gs n c p L high
    (by
      intro i hi
      obtain ⟨eq, hp, hc, pos, cap, _⟩ := hi.1
      have bound := hp.1.2.1
      exact ⟨eq, hc, by omega, by omega⟩)
    (Pay.of_le (fun _ _ => Nat.le_refl _))
  refine Num.save q ?_
  intro D result old
  have stop := (Num.lit D 0).cons result
  have next := (Num.lit D 1).cons ((old n).cons ((old p).cons ((old c).cons (old twice))))
  refine Can.congr (Can.ite (result.le (old n)) (stop.on _) (next.on _)) ?_
  intro i _
  by_cases hit : (call i.1 i.2).value ≤ i.2.n <;>
    unfold call at hit <;> simp [step, call, C, context, hit, tag, args]

def loop (gs : ProbeImpl) : Impl args pre out pot :=
  Impl.loop bounded law (body gs)

end Query.LocalSearch

def localPeriod_impl (gs : ProbeImpl) : LocalPeriodImpl := by
  intro k
  let C := context queryArgs
    (fun a x => x.1 = a.n ∧ Least (Period a.w a.n) x.2.1 ∧ x.2.2 ≤ a.n)
    (fun a x => (localPeriod a.w x.1 x.2.1 x.2.2).work) k
  have n : Num C (fun i => i.2.1) := Num.reg C 0 (fun _ => rfl)
  have p : Num C (fun i => i.2.2.1) := Num.reg C 1 (fun _ => rfl)
  have c : Num C (fun i => i.2.2.2) := Num.reg C 2 (fun _ => rfl)
  let edge := fun i : Tape × Query3 => i.2.2.2 = 0 ∨ i.2.2.2 = i.2.1
  apply Can.branch ((c.eq (Num.lit C 0)).or (c.eq n))
  · refine Can.congr (Num.lit _ 1) ?_
    intro i hi
    simp only [localPeriod, hi.2, ↓reduceIte]
  · let D := C.on (fun i => ¬edge i)
    have run := (Query.LocalSearch.loop gs).call (C := D)
      (fun i => ⟨i.2.1, i.2.2.1, i.2.2.2, 1, i.2.1⟩)
      ((n.cons (p.cons (c.cons (Num.lit C 1)))).on _)
      (by
        intro i hi
        obtain ⟨eq, hp, hc⟩ := hi.1.1
        dsimp only [Query.LocalSearch.pre, D, C, Ctx.on, context]
        rw [eq]
        exact ⟨rfl, hp, hc, by decide, hp.1.1, Nat.lt_succ_of_le hp.1.2.1⟩)
      (Pay.of_le (by
        intro i hi
        have h := hi.2
        unfold edge at h
        simp only [D, C, context, Ctx.on, localPeriod, h, ↓reduceIte, Query.LocalSearch.pot,
          Query.LocalSearch.result]
        exact Nat.le_refl _))
    refine Can.congr run ?_
    intro i hi
    have h := hi.2
    unfold edge at h
    simp only [D, C, Ctx.on, context, localPeriod, h, ↓reduceIte, Query.LocalSearch.out,
      Query.LocalSearch.result]

end Leftmost.RAM

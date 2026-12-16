import RAMQueryLaws
import RAMQueryBlock

/-!
# Longest repeated prefix on the word machine

An active block doubles the scale when its cap is attained. Otherwise
the pointer moves to the next block. Both branches keep the best length.
-/

namespace Leftmost.RAM

open PrimitiveOps

namespace Query.Prefix

private def body (gs : ProbeImpl) :
    Impl args pre (fun a s => tag args (step a s)) fee := by
  intro k
  let C := context args pre fee k
  have n : Num C (fun i => i.2.n) := Num.reg C 0 (fun _ => rfl)
  have p : Num C (fun i => i.2.p) := Num.reg C 1 (fun _ => rfl)
  have lo : Num C (fun i => i.2.lo) := Num.reg C 2 (fun _ => rfl)
  have L : Num C (fun i => i.2.L) := Num.reg C 3 (fun _ => rfl)
  have best : Num C (fun i => i.2.best) := Num.reg C 4 (fun _ => rfl)
  let active := fun i : Tape × State => i.2.lo < i.2.p
  have hi := p.min (lo.add L)
  have q := block_num gs (n.on active) (lo.on active) (hi.on active) (L.on active)
    (by
      intro i hx
      obtain ⟨eq, hp, _, _, cap, _, _⟩ := hx.1.1
      have go : i.2.lo < i.2.p := hx.2
      exact ⟨eq, by omega, cap, Nat.min_le_right _ _⟩)
    (Pay.of_le (by
      intro i hx
      change (call i.1 i.2).work ≤ fee i.1 i.2
      exact Nat.le_of_eq (ite_eq_left hx.2).symm))
  apply Can.branch (lo.lt p)
  · refine Num.save q ?_
    intro D value old
    have twice := old (((Num.lit C 2).mul L).on active)
    have grow := value.eq twice
    have nextLo := Num.ite grow ((old (lo.on active)).on _)
      ((old ((lo.add L).on active)).on _)
    have nextL := Num.ite grow (twice.on _) ((old (L.on active)).on _)
    have record := (old (best.on active)).max value
    have next := (Num.lit D 1).cons ((old (n.on active)).cons ((old (p.on active)).cons
      (nextLo.cons (nextL.cons record))))
    refine Can.congr next ?_
    intro i hi
    have go : i.2.lo < i.2.p := hi.2
    simp only [step, go, ↓reduceIte]
    rfl
  · refine Can.congr (((Num.lit C 0).cons best).on _) ?_
    intro i hi
    simp only [step, hi.2, ↓reduceIte]
    rfl

def loop (gs : ProbeImpl) : Impl args pre out pot :=
  Impl.loop bounded law (body gs)

end Query.Prefix

def longest_impl (gs : ProbeImpl) : LongestImpl := by
  intro k
  let C := context (fun x : Nat × Nat => [x.1, x.2])
    (fun a x => x.1 = a.n ∧ Least (Period a.w a.n) x.2)
    (fun a x => (longest a.w x.1 x.2).work) k
  have n : Num C (fun i => i.2.1) := Num.reg C 0 (fun _ => rfl)
  have p : Num C (fun i => i.2.2) := Num.reg C 1 (fun _ => rfl)
  have one := Num.lit C 1
  refine (Query.Prefix.loop gs).call (C := C)
    (fun i => ⟨i.2.1, i.2.2, 1, 1, 0, i.2.2 + i.2.1⟩)
    (n.cons (p.cons (one.cons (one.cons (Num.lit C 0)))))
    ?_ (Pay.of_le (fun _ _ => Nat.le_refl _))
  intro i hi
  obtain ⟨eq, hp⟩ := hi.1
  have := i.1.pos
  have pn := hp.1.2.1
  dsimp only [Query.Prefix.pre, C, context]
  exact ⟨eq, by omega, by omega, by decide, by omega, Nat.zero_le _, by omega⟩

end Leftmost.RAM

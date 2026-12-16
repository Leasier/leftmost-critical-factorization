import RAMQueryLaws
import RAMQueryPieces

/-!
# Minimum global period on the word machine

The back edge carries the input length, the doubled scale and the largest
border seen up to this scale. The work of each search is charged to its
own iteration of the outer loop.
-/

namespace Leftmost.RAM

open PrimitiveOps

namespace Query.Border

private def body (gs : ProbeImpl) :
    Impl args pre (fun a s => tag args (step a s)) fee := by
  intro k
  let C := context args pre fee k
  have n : Num C (fun i => i.2.n) := Num.reg C 0 (fun _ => rfl)
  have L : Num C (fun i => i.2.L) := Num.reg C 1 (fun _ => rfl)
  have best : Num C (fun i => i.2.best) := Num.reg C 2 (fun _ => rfl)
  let active := fun i : Tape × State => i.2.L < i.2.n
  have twice := (Num.lit C 2).mul L
  have high := (twice.sub (Num.lit C 1)).min (n.sub (Num.lit C 1))
  have q := border_num gs (n.on active) (L.on active) (high.on active)
    (by
      intro i hi
      obtain ⟨eq, pos, _, _, _⟩ := hi.1.1
      have go : i.2.L < i.2.n := hi.2
      exact ⟨eq, by omega, by omega, by omega⟩)
    (Pay.of_le (by
      intro i hi
      change (call i.1 i.2).work ≤ fee i.1 i.2
      exact Nat.le_of_eq (ite_eq_left hi.2).symm))
  have next := ((Num.lit C 1).on active).cons ((n.on active).cons
    ((twice.on active).cons ((best.on active).max q)))
  have stop := (Num.lit C 0).cons (n.sub best)
  refine Can.congr (Can.ite (L.lt n) next (stop.on _)) ?_
  intro i _
  dsimp only [step]
  split <;> rfl

def loop (gs : ProbeImpl) : Impl args pre out pot :=
  Impl.loop bounded law (body gs)

end Query.Border

def period_impl (gs : ProbeImpl) : PeriodImpl := by
  intro k
  let C := context (fun n => [n]) (fun a n => n = a.n) (fun a n => (period a.w n).work) k
  have n : Num C (fun i => i.2) := Num.reg C 0 (fun _ => rfl)
  refine (Query.Border.loop gs).call (C := C) (fun i => ⟨i.2, 1, 0, i.2⟩)
    (n.cons ((Num.lit C 1).cons (Num.lit C 0))) ?_ (Pay.of_le (fun _ _ => Nat.le_refl _))
  intro i hi
  have eq : i.2 = i.1.n := hi.1
  have := i.1.pos
  dsimp only [Query.Border.pre]
  exact ⟨eq, by decide, by omega, Nat.zero_le _, by omega⟩

end Leftmost.RAM

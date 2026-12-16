import RAMQuerySeekLaw
import RAMTools

/-!
# Building a first-match loop

The parameters of the test are computed once. A `Seek.Check` proof
constructs a constant-cost test from those words and the current index.
The loop retains these parameters across transitions.
-/

namespace Leftmost.RAM

variable {I : Type} {C : Ctx I} {params : I → List Nat} {lo len : I → Nat}

namespace Seek

variable (P : Tape → I → Nat → Prop) [∀ a i, DecidablePred (P a i)]

def Check (params : I → List Nat) : Type 1 :=
  ∀ {J : Type} (D : Ctx J) (x : J → I) (j : J → Nat),
    Can D (fun y => params (x y)) → Num D j → Test D (fun y => P (D.a y) (x y) (j y))

private def body (test : Check P params) (k : Nat) :
    Impl (args params) (pre params k) (fun a x => tag (args params) (step P a x))
      (fun _ _ => 0) := by
  intro b
  let C := context (args params) (pre params k) (fun _ _ => 0) b
  have j : Num C (fun y => y.2.1) := Num.reg C 0 (fun _ => rfl)
  have f : Num C (fun y => y.2.2.1) := Num.reg C 1 (fun _ => rfl)
  have kept : Can C (fun y => params y.2.2.2) := (Can.input C).drop 2
  have hit := test C (fun y => y.2.2.2) _ kept j
  have done := (Num.lit C 0).cons j
  have next := (Num.lit C 1).cons ((j.add (Num.lit C 1)).cons
    ((f.sub (Num.lit C 1)).cons kept))
  have advance := Can.ite hit (done.on _) (next.on _)
  refine Can.congr (Can.ite (f.eq (Num.lit C 0)) (done.on _) (advance.on _)) ?_
  intro y _
  dsimp only [C, step, context]
  split
  · rfl
  · by_cases found : P y.1 y.2.2.2 y.2.1 <;> simp [found, tag, args]

def impl (test : Check P params) (k : Nat) :
    Impl (args params) (pre params k) (out P) (pot P) :=
  Impl.loop (bounded params k) (law P params k) (body P test k)

end Seek

/-- Charging the number of successful advances suffices, even when the
maximum possible search interval is much longer. -/
def Can.search (data : Can C params) (P : Tape → I → Nat → Prop)
    [∀ a i, DecidablePred (P a i)] (test : Seek.Check P params)
    (start : Num C lo) (fuel : Num C len)
    (size : ∀ i, C.ok i → lo i + len i ≤ (C.a i).n + 1)
    (pay : Pay C (fun i => seek (P (C.a i) i) (lo i) (len i) - lo i)) :
    Num C (fun i => seek (P (C.a i) i) (lo i) (len i)) := by
  obtain ⟨k, bound⟩ := data.bound
  exact (Seek.impl P test k).call (fun i => (lo i, len i, i)) (start.cons (fuel.cons data))
    (fun i hi => ⟨size i hi, bound i hi⟩) pay

/-- Alternative budget when a whole comparison window is charged. -/
def Can.scan (data : Can C params) (P : Tape → I → Nat → Prop)
    [∀ a i, DecidablePred (P a i)] (test : Seek.Check P params)
    (start : Num C lo) (fuel : Num C len)
    (size : ∀ i, C.ok i → lo i + len i ≤ (C.a i).n + 1) (pay : Pay C len) :
    Num C (fun i => seek (P (C.a i) i) (lo i) (len i)) := by
  apply data.search P test start fuel size
  obtain ⟨k, hold⟩ := pay
  refine ⟨k, ?_⟩
  intro i hi
  dsimp only
  have := (seek_spec (P (C.a i) i) (lo i) (len i)).2.1
  exact Nat.le_trans (by omega) (hold i hi)

end Leftmost.RAM

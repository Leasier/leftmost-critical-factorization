import RAMTools

/-!
# Sharing an intermediate result in a word program

A fixed-width result is computed once and prepended to the old argument.
The continuation can recover both components by taking and dropping this
prefix. Its uses of the result thus read the saved words.
-/

namespace Leftmost.RAM

variable {I : Type} {C : Ctx I} {v u : I → List Nat}

def Ctx.replace (C : Ctx I) {u : I → List Nat} (h : Can C u) : Ctx I :=
  ⟨C.a, u, C.ok, C.budget, h.bound, ⟨h.result.count,fun i hi => (h.result.check i hi).1⟩⟩

/-- Give a fixed-size frame its exact length. In particular, one packed
field occupies a single register however many index words it needs. -/
def Ctx.frame (C : Ctx I) (m : Nat) (len : ∀ i, (C.arg i).length = m) : Ctx I :=
  {C with count := ⟨m,fun i _ => Nat.le_of_eq (len i)⟩}

def Can.frame (C : Ctx I) (m : Nat) (len : ∀ i, (C.arg i).length = m)
    (h : Can (C.frame m len) v) : Can C v :=
  ⟨h.code,h.k,h.ticks,⟨h.result.count,h.result.width,h.result.check⟩,h.run⟩

def Can.follow (h : Can C u) (body : Can (C.replace h) v) : Can C v := by
  obtain ⟨q,l,d,sq,run⟩ := body
  obtain ⟨p,k,c,_,build⟩ := h
  refine ⟨.seq p q,max k l,c+d+1,⟨sq.count,sq.width,sq.check⟩,?_⟩
  intro i hi
  obtain ⟨s, left, sa⟩ := build i hi
  obtain ⟨t, right, tb⟩ := run i hi
  change t ≤ d * (C.budget i + 1) at tb
  refine ⟨_, .seq (left.mono (by omega)) (right.mono (by omega)), ?_⟩
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  omega

def Can.sized (h : Can C u) (width : Nat) (len : ∀ i, (u i).length = width) : Can C u :=
  {h with result := ⟨width,h.result.width,fun i hi =>
    ⟨Nat.le_of_eq (len i),(h.result.check i hi).2⟩⟩}

def Can.save (h : Can C u) (width : Nat) (len : ∀ i, (u i).length = width)
    (body : let D := C.replace ((h.sized width len).append (Can.input C))
            Can D u → (∀ {g : I → List Nat}, Can C g → Can D g) → Can D v) :
    Can C v := by
  let D := C.replace ((h.sized width len).append (Can.input C))
  have old : Can D C.arg := by
    apply Can.congr ((Can.input D).drop width)
    intro i _
    change ((u i) ++ C.arg i).drop width = C.arg i
    rw [← len i, List.drop_left]
  have saved : Can D u := by
    apply Can.congr ((Can.input D).take width)
    intro i _
    change ((u i) ++ C.arg i).take width = u i
    rw [← len i, List.take_left]
  exact Can.follow ((h.sized width len).append (Can.input C))
    (body {saved with result := ⟨width,h.result.width,(h.sized width len).result.check⟩} (fun g =>
      old.follow ⟨g.code,g.k,g.ticks,⟨g.result.count,g.result.width,g.result.check⟩,g.run⟩))

/-- Specialization for a single word and numeric arguments. -/
def Num.save {f : I → Nat} (h : Num C f)
    (body : let D := C.replace ((Can.sized h 1 (fun _ => rfl)).append (Can.input C))
            Num D f → (∀ {g : I → Nat}, Num C g → Num D g) → Can D v) :
    Can C v :=
  Can.save h 1 (fun _ => rfl) (fun saved old => body saved (fun g => old g))

end Leftmost.RAM

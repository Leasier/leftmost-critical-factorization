import RAMRecord

/-! Extracting both record types by a shift, mask and field arithmetic. -/
namespace Leftmost.RAM

variable {I : Type} {C : Ctx I} {table b : I → Nat}

def Num.slotBits (t : Num C table) (j : Num C b) :
    Num C (fun i => (table i >>> (30*b i)) &&& (2^30-1)) :=
  (t.shr ((Num.lit C 30).mul j)).band (Num.lit C (2^30-1))

def Num.pending (t : Num C table) (j : Num C b) :
    Can C (fun i => Leftmost.RAM.pending (readSlot (table i) (b i)).pending) := by
  have v := (t.slotBits j).mod (Num.lit C 512)
  have r := v.mod (Num.lit C 128)
  have z := Num.lit C 0
  have o := Num.lit C 1
  have empty := z.cons (z.cons z)
  have full := o.cons ((r.sub o).cons (v.div (Num.lit C 128)))
  apply Can.congr (Can.ite (r.eq z) (empty.on _) (full.on _))
  intro i _
  simp only [readSlot, Slot.decode, getPending]
  split <;> rfl

def Num.saved (t : Num C table) (j : Num C b) :
    Can C (fun i => Leftmost.RAM.saved (readSlot (table i) (b i)).saved) := by
  have v := (t.slotBits j).div (Num.lit C 512)
  have r := v.mod (Num.lit C 128)
  have z := Num.lit C 0
  have o := Num.lit C 1
  have empty := z.cons (z.cons (z.cons z))
  have full := o.cons ((r.sub o).cons (((v.div (Num.lit C 128)).mod (Num.lit C 8)).cons
    (v.div (Num.lit C 1024))))
  apply Can.congr (Can.ite (r.eq z) (empty.on _) (full.on _))
  intro i _
  simp only [readSlot, Slot.decode, getTarget]
  split <;> rfl

end Leftmost.RAM

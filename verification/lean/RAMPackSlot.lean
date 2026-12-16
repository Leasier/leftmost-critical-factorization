import RAMReadSlot

/-!
# Computing a changed slot from its fields

The current bucket, pending record and optional installation are
supplied once by the caller. In the loop, a pair of right shifts gives
the displacement of a saved target. No logarithm or candidate search
is performed here.
-/

namespace Leftmost.RAM.Refresh

variable {I : Type} {C : Ctx I} {b d l r : I → Nat}

def encode_pending {p : I → Option Pending} (h : Can C (fun i => pending (p i))) :
    Num C (fun i => pendingBits (p i)) := by
  have zero := Num.lit C 0
  have bits := ((h.get 1).add (Num.lit C 1)).add ((Num.lit C 128).mul (h.get 2))
  refine Num.congr (Num.ite ((h.get 0).eq zero) (zero.on _) (bits.on _)) ?_
  intro i _
  cases p i <;> rfl

def encode_target {t : I → Option Target} (h : Can C (fun i => saved (t i))) :
    Num C (fun i => targetBits (t i)) := by
  have zero := Num.lit C 0
  have top := (h.get 2).add ((Num.lit C 8).mul (h.get 3))
  have bits := ((h.get 1).add (Num.lit C 1)).add ((Num.lit C 128).mul top)
  refine Num.congr (Num.ite ((h.get 0).eq zero) (zero.on _) (bits.on _)) ?_
  intro i _
  cases t i <;> rfl

def update_pending {old new : I → Option Pending}
    (current : Num C (fun i => bucket (d i))) (index : Num C b)
    (prev : Can C (fun i => pending (old i))) (push : Can C (fun i => pending (new i))) :
    Can C (fun i => pending (updatePending (d i) (b i) (old i) (new i))) := by
  have zero := Num.lit C 0
  have blank := zero.cons (zero.cons zero)
  have lower := Can.ite (index.eq current) (push.on _) (blank.on _)
  refine Can.congr (Can.ite (current.lt index) (prev.on _) (lower.on _)) ?_
  intro i _
  simp only [updatePending]
  split
  · rfl
  split <;> rfl

def move_saved {t : I → Option Target}
    (index : Num C b) (start : Num C l) (stop : Num C r) (prev : Can C (fun i => saved (t i))) :
    Can C (fun i => saved (moveTarget (b i) (l i) (r i) (t i))) := by
  have depth := index.div (Num.lit C 8)
  have shift := (stop.shr depth).sub (start.shr depth)
  have zero := Num.lit C 0
  have one := Num.lit C 1
  have delta := prev.get 2
  have keep := ((prev.get 0).eq one).and (shift.le delta)
  have moved := one.cons ((prev.get 1).cons ((delta.sub shift).cons (prev.get 3)))
  have blank := zero.cons (zero.cons (zero.cons zero))
  refine Can.congr (Can.ite keep (moved.on _) (blank.on _)) ?_
  intro i _
  dsimp only
  cases t i with
  | none => rfl
  | some t =>
    simp [moveTarget, saved, Nat.shiftRight_eq_div_pow, bandScale]
    split <;> rfl

def update_saved {t : I → Option Target} {u : I → Option (Nat × Target)}
    (index : Num C b) (start : Num C l) (stop : Num C r)
    (prev : Can C (fun i => saved (t i))) (put : Can C (fun i => fresh (u i))) :
    Can C (fun i => saved (updateSaved (l i) (r i) (b i) (t i) (u i))) := by
  have one := Num.lit C 1
  have replace := ((put.get 0).eq one).and (index.eq (put.get 1))
  have installed := one.cons ((put.get 2).cons ((put.get 3).cons (put.get 4)))
  have moved := move_saved index start stop prev
  refine Can.congr (Can.ite replace (installed.on _) (moved.on _)) ?_
  intro i _
  dsimp only
  cases u i with
  | none => rfl
  | some pair =>
    rcases pair with ⟨j,target⟩
    simp [fresh, updateSaved]
    split <;> rfl

def changed (x : I → Refresh) (input : Can C (fun i => (x i).args)) (index : Num C b) :
    Num C (fun i => ((x i).entries (b i)).encode) := by
  have table : Num C (fun i => (x i).table) := input.get 0
  have start : Num C (fun i => (x i).i) := input.get 1
  have stop : Num C (fun i => (x i).q) := input.get 2
  have current : Num C (fun i => bucket (x i).d) := input.get 3
  have push : Can C (fun i => pending (x i).push) := by
    refine (input.drop 5 |>.take 3).congr ?_
    intro i _
    unfold args
    cases (x i).push <;> rfl
  have put : Can C (fun i => fresh (x i).put) := by
    refine (input.drop 8).congr ?_
    intro i _
    unfold args
    cases (x i).push <;> rfl
  have p := update_pending current index (table.pending index) push
  have t := update_saved index start stop (table.saved index) put
  exact (encode_pending p).add ((Num.lit C 512).mul (encode_target t))

end Leftmost.RAM.Refresh

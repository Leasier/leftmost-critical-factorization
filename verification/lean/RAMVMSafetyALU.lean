import RAMVMSafety

/-!
# Finite-word arithmetic for the register machine

The ALU consumes two unsigned words. Addition and multiplication wrap.
Subtraction saturates at zero, and division and remainder have Lean's
unsigned zero-divisor conventions. Both input indices are checked in
the same word width before an equality query.
-/

namespace Leftmost.RAM.VM.Bits

variable {w x : Nat}

theorem unpack (h : x < 2 ^ w) : (BitVec.ofNat w x).toNat = x := by
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]

def satSub (a b : BitVec w) := if b ≤ a then a - b else 0#w

theorem satSub_eq (a b : BitVec w) : (satSub a b).toNat = a.toNat - b.toNat := by
  unfold satSub
  split
  · exact BitVec.toNat_sub_of_le ‹_›
  · rename_i gt
    rw [BitVec.le_def] at gt
    rw [BitVec.toNat_zero,Nat.sub_eq_zero_of_le (by omega)]

def index (n a : BitVec w) := if a < n then a else 0#w

theorem index_eq (n a : BitVec w) : (index n a).toNat = idx n.toNat a.toNat := by
  unfold index idx
  simp only [BitVec.lt_def]
  split <;> rfl

def alu (same : BitVec w → BitVec w → Bool) (n : BitVec w) (op : Bin)
    (a b : BitVec w) : BitVec w :=
  match op with
  | .add => a + b
  | .sub => satSub a b
  | .mul => a * b
  | .div => a / b
  | .mod => a % b
  | .min => if a ≤ b then a else b
  | .max => if a ≤ b then b else a
  | .eq => if a = b then 1#w else 0#w
  | .lt => if a < b then 1#w else 0#w
  | .le => if a ≤ b then 1#w else 0#w
  | .shl => if b < BitVec.ofNat w w then a <<< b else 0#w
  | .shr => a >>> b
  | .band => a &&& b
  | .sym => if n = 0#w then 1#w else if same (index n a) (index n b) then 1#w else 0#w

def query (same : Nat → Nat → Bool) (i j : BitVec w) := same i.toNat j.toNat

theorem alu_eq (same : Nat → Nat → Bool) (n : BitVec w) (op : Bin) (a b : BitVec w) :
    (alu (query same) n op a b).toNat = Machine.alu same n.toNat w op a.toNat b.toNat := by
  cases op <;> simp only [alu,Machine.alu,Machine.word]
  · exact BitVec.toNat_add _ _
  · rw [satSub_eq,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt)]
  · exact BitVec.toNat_mul _ _
  · rw [← BitVec.toNat_udiv,Nat.mod_eq_of_lt (a/b).isLt]
  · rw [← BitVec.toNat_umod,Nat.mod_eq_of_lt (a%b).isLt]
  · simp only [BitVec.le_def]
    split
    · rw [Nat.min_eq_left ‹_›,Nat.mod_eq_of_lt a.isLt]
    · rw [Nat.min_eq_right (by omega),Nat.mod_eq_of_lt b.isLt]
  · simp only [BitVec.le_def]
    split
    · rw [Nat.max_eq_right ‹_›,Nat.mod_eq_of_lt b.isLt]
    · rw [Nat.max_eq_left (by omega),Nat.mod_eq_of_lt a.isLt]
  · simp only [BitVec.toNat_inj]
    split <;> rfl
  · simp only [BitVec.lt_def]
    split <;> rfl
  · simp only [BitVec.le_def]
    split <;> rfl
  · simp only [BitVec.lt_def,unpack (Nat.lt_two_pow_self (n := w))]
    split
    · exact BitVec.toNat_shiftLeft
    · rfl
  · rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) a.isLt)]
    exact BitVec.toNat_ushiftRight _ _
  · rw [← BitVec.toNat_and,Nat.mod_eq_of_lt (a &&& b).isLt]
  · have hz : n = 0#w ↔ n.toNat = 0 := by rw [← BitVec.toNat_inj,BitVec.toNat_zero]
    simp only [hz,query,index_eq,index_eq]
    split
    · rfl
    · split <;> rfl

end Leftmost.RAM.VM.Bits

import RAMVM

/-!
# Fixed-width instruction encoding and word size

Each ROM address selects one record of eight words. The fields are
an instruction tag, a destination tag and address, a binary opcode,
and two argument tags with their payloads. A branch stores its
displacement in the unused destination address field. Untouched
fields are zero. Program size and maximal immediate are static.
-/

namespace Leftmost.RAM.VM

def Arg.payload : Arg → Nat
  | .lit v | .cell v => v
  | _ => 0

def Dest.payload : Dest → Nat
  | .cell v => v
  | _ => 0

def Arg.parse (tag value : Nat) : Arg :=
  match tag with
  | 0 => .lit value | 1 => .cell value | 2 => .i | 3 => .j
  | 4 => .rem | 5 => .tmp | _ => .source

def Dest.parse (tag value : Nat) : Dest :=
  match tag with
  | 0 => .cell value | 1 => .i | 2 => .j | 3 => .rem | 4 => .tmp | _ => .sink

def parseBin : Nat → Bin
  | 0 => .add | 1 => .sub | 2 => .mul | 3 => .div | 4 => .mod
  | 5 => .min | 6 => .max | 7 => .eq | 8 => .lt | 9 => .le
  | 10 => .shl | 11 => .shr | 12 => .band | _ => .sym

theorem Arg.roundtrip (a : Arg) : parse a.ctorIdx a.payload = a := by cases a <;> rfl
theorem Dest.roundtrip (a : Dest) : parse a.ctorIdx a.payload = a := by cases a <;> rfl
theorem parseBin_eq (op : Bin) : parseBin op.ctorIdx = op := by cases op <;> rfl

abbrev Record := Vector Nat 8

def Instr.encode : Instr → Record
  | .mov dst x => #v[0,dst.ctorIdx,dst.payload,0,x.ctorIdx,x.payload,0,0]
  | .calc dst op x y =>
    #v[1,dst.ctorIdx,dst.payload,op.ctorIdx,x.ctorIdx,x.payload,y.ctorIdx,y.payload]
  | .zero x skip => #v[2,0,skip,0,x.ctorIdx,x.payload,0,0]
  | .back offset => #v[3,0,offset,0,0,0,0,0]
  | .halt => #v[4,0,0,0,0,0,0,0]

def decode (r : Record) : Instr :=
  match r[0] with
  | 0 => .mov (Dest.parse r[1] r[2]) (Arg.parse r[4] r[5])
  | 1 => .calc (Dest.parse r[1] r[2]) (parseBin r[3])
      (Arg.parse r[4] r[5]) (Arg.parse r[6] r[7])
  | 2 => .zero (Arg.parse r[4] r[5]) r[2]
  | 3 => .back r[2]
  | _ => .halt

theorem decode_encode (op : Instr) : decode op.encode = op := by
  cases op with
  | mov dst x =>
    change Instr.mov (Dest.parse dst.ctorIdx dst.payload) (Arg.parse x.ctorIdx x.payload) = _
    rw [Dest.roundtrip,Arg.roundtrip]
  | «calc» dst op x y =>
    change Instr.calc (Dest.parse dst.ctorIdx dst.payload) (parseBin op.ctorIdx)
      (Arg.parse x.ctorIdx x.payload) (Arg.parse y.ctorIdx y.payload) = _
    rw [Dest.roundtrip,parseBin_eq,Arg.roundtrip,Arg.roundtrip]
  | zero x j => exact congrArg (fun a => Instr.zero a j) x.roundtrip
  | back | halt => rfl

def image (rom : ROM) := rom.map Instr.encode

theorem image_size (rom : ROM) : (image rom).size = rom.size := Array.size_map

theorem fetch_image (rom : ROM) (pc : Nat) :
    (image rom)[pc]?.map decode = rom[pc]? := by
  rw [image,Array.getElem?_map]
  cases rom[pc]? <;> simp [decode_encode]

/-- Maximal variable field, including every immediate and direct address. -/
def Instr.limit : Instr → Nat
  | .mov dst x => max dst.payload x.payload
  | .calc dst _ x y => max dst.payload (max x.payload y.payload)
  | .zero x skip => max skip x.payload
  | .back offset => offset
  | .halt => 0

def largest (rom : ROM) := rom.foldl (fun v op => max v op.limit) 0

theorem limit_le {rom : ROM} {i : Nat} (h : i < rom.size) : rom[i].limit ≤ largest rom := by
  unfold largest
  apply Array.foldl_induction (fun j peak => i < j → rom[i].limit ≤ peak) _ _ h
  · omega
  · intro j peak ih seen
    by_cases eq : i = j.val
    · subst i
      exact Nat.le_max_right _ _
    exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

private theorem arg_tag_le (x : Arg) : x.ctorIdx ≤ 6 := by
  cases x with
  | lit => exact Nat.zero_le _
  | cell => exact show 1 ≤ 6 by decide
  | _ => decide

private theorem dest_tag_le (x : Dest) : x.ctorIdx ≤ 5 := by
  cases x with
  | cell => exact Nat.zero_le _
  | _ => decide

private theorem bin_tag_le (op : Bin) : op.ctorIdx ≤ 13 := by
  cases op <;> decide

theorem Instr.fields (op : Instr) {v : Nat} (h : v ∈ op.encode.toList) :
    v ≤ max 13 op.limit := by
  cases op with
  | mov dst x =>
    have := arg_tag_le x
    have := dest_tag_le dst
    simp [encode] at h
    simp only [limit]
    omega
  | «calc» dst op x y =>
    have := arg_tag_le x
    have := arg_tag_le y
    have := dest_tag_le dst
    have := bin_tag_le op
    simp [encode] at h
    simp only [limit]
    omega
  | zero x skip =>
    have := arg_tag_le x
    simp [encode] at h
    simp only [limit]
    omega
  | back | halt =>
    simp [encode] at h
    simp only [limit]
    omega

/-- Allow even a speculative forward address calculation. Actual
program counters will separately be shown to address the ROM. -/
def staticLimit (d : Nat) (rom : ROM) := max (d+24) (rom.size + largest rom)

def multiplier (k d : Nat) (rom : ROM) := max k ((staticLimit d rom).log2 + 1)

def space (k d : Nat) (rom : ROM) := (d+24) * multiplier k d rom

theorem multiplier_ge (k d : Nat) (rom : ROM) : k ≤ multiplier k d rom := Nat.le_max_left _ _

theorem fits_static {d n k x : Nat} {rom : ROM} (h : x ≤ staticLimit d rom) :
    Fits n (multiplier k d rom) x := by
  have pos : staticLimit d rom ≠ 0 := by unfold staticLimit; omega
  apply Nat.lt_of_le_of_lt h
  exact (Nat.log2_lt pos).mp (Nat.le_trans (Nat.le_max_right _ _)
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos n.log2)))

theorem fits_d (n k d : Nat) (rom : ROM) : Fits n (multiplier k d rom) d :=
  fits_static (by unfold staticLimit; omega)

structure FileFits (n k : Nat) {d : Nat} (s : File d) : Prop where
  mem : ∀ i : Nat, ∀ hi : i < d, Fits n k s.mem[i]
  i : Fits n k s.i
  j : Fits n k s.j
  rem : Fits n k s.rem
  tmp : Fits n k s.tmp

end Leftmost.RAM.VM

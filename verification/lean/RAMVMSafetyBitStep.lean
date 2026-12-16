import RAMVMSafetyALU

/-!
# A transition on a finite word file and a finite word ROM

The register and data bank types enforce the word bound. ROM decoding
uses the unsigned interpretation of each of the eight fields. This is
also how a data address selects a cell in the vector. Arithmetic and
branches, including the program counter, operate on fixed-width words.
-/

namespace Leftmost.RAM.VM.Bits

variable {w d pc memory : Nat} {e : Env} {s : VM.File d} {op : Instr}

structure File (w d : Nat) where
  mem : Vector (BitVec w) d
  i : BitVec w
  j : BitVec w
  rem : BitVec w
  tmp : BitVec w

abbrev Row (w : Nat) := Vector (BitVec w) 8

def pack (w : Nat) (s : VM.File d) : File w d :=
  ⟨s.mem.map (BitVec.ofNat w),BitVec.ofNat w s.i,BitVec.ofNat w s.j,
    BitVec.ofNat w s.rem,BitVec.ofNat w s.tmp⟩

def state (w : Nat) (r : Nat × VM.File d) := (BitVec.ofNat w r.1,pack w r.2)

def image (w : Nat) (rom : ROM) : Array (Row w) :=
  (VM.image rom).map fun row => row.map (BitVec.ofNat w)

def get (s : File w d) : Arg → BitVec w
  | .lit v => BitVec.ofNat w v
  | .cell a => s.mem[a]?.getD 0#w
  | .i => s.i
  | .j => s.j
  | .rem => s.rem
  | .tmp => s.tmp
  | .source => s.mem[s.i.toNat]?.getD 0#w

def write (s : File w d) (a : Nat) (v : BitVec w) : File w d :=
  if h : a < d then {s with mem := s.mem.set a v h} else s

def put (s : File w d) (v : BitVec w) : Dest → File w d
  | .cell a => write s a v
  | .i => {s with i := v}
  | .j => {s with j := v}
  | .rem => {s with rem := v}
  | .tmp => {s with tmp := v}
  | .sink => write s s.j.toNat v

def exec (same : BitVec w → BitVec w → Bool) (n pc : BitVec w) (s : File w d) :
    Instr → Option (BitVec w × File w d)
  | .mov dst x => some (pc+1,put s (get s x) dst)
  | .calc dst op x y => some (pc+1,put s (alu same n op (get s x) (get s y)) dst)
  | .zero x skip => some (if get s x = 0#w then pc+1+BitVec.ofNat w skip else pc+1,s)
  | .back offset => some (satSub pc (BitVec.ofNat w offset),s)
  | .halt => none

def step (same : BitVec w → BitVec w → Bool) (n : BitVec w) (rom : Array (Row w))
    (pc : BitVec w) (s : File w d) : Option (BitVec w × File w d) :=
  rom[pc.toNat]?.bind fun row => exec same n pc s (decode (row.map BitVec.toNat))

theorem get_pack (ok : FileFits e.n e.k s) (x : Arg) :
    get (pack e.width s) x = BitVec.ofNat e.width (x.get s) := by
  have addr : (BitVec.ofNat e.width s.i).toNat = s.i := unpack ok.i
  cases x with
  | cell a =>
    simp only [get,pack,Arg.get,read,Vector.getElem?_map]
    cases s.mem[a]? <;> rfl
  | source =>
    simp only [get,pack,Arg.get,read,Vector.getElem?_map,addr]
    cases s.mem[s.i]? <;> rfl
  | _ => rfl

theorem write_pack (a v : Nat) :
    write (pack w s) a (BitVec.ofNat w v) = pack w {s with mem := VM.write s.mem a v} := by
  unfold write VM.write
  split
  · simp only [pack,Vector.map_set]
  · rfl

theorem put_pack (ok : FileFits e.n e.k s) (dst : Dest) (v : Nat) :
    put (pack e.width s) (BitVec.ofNat e.width v) dst = pack e.width (dst.put s v) := by
  cases dst with
  | cell => exact write_pack _ _
  | sink =>
    have addr : (BitVec.ofNat e.width s.j).toNat = s.j := unpack ok.j
    rw [put,show (pack e.width s).j.toNat = s.j from addr]
    exact write_pack _ _
  | _ => rfl

private theorem alu_pack {n a b : Nat} (same : Nat → Nat → Bool) (op : Bin)
    (hn : n < 2 ^ w) (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    alu (query same) (BitVec.ofNat w n) op (BitVec.ofNat w a) (BitVec.ofNat w b) =
      BitVec.ofNat w (Machine.alu same n w op a b) := by
  apply BitVec.toNat_inj.mp
  have bound : Machine.alu same n w op a b < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [alu_eq,unpack hn,unpack ha,unpack hb,unpack bound]

private theorem satSub_pack {a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    satSub (BitVec.ofNat w a) (BitVec.ofNat w b) = BitVec.ofNat w (a-b) := by
  apply BitVec.toNat_inj.mp
  rw [satSub_eq,unpack ha,unpack hb,unpack (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha)]

private theorem zero_iff {a : Nat} (ha : a < 2 ^ w) : BitVec.ofNat w a = 0#w ↔ a = 0 := by
  rw [← BitVec.toNat_inj,unpack ha,BitVec.toNat_zero]

theorem exec_eq (ok : Stored e pc s memory) (l : Loaded e pc s op) :
    exec (query e.same) (BitVec.ofNat e.width e.n) (BitVec.ofNat e.width pc) (pack e.width s) op =
      (op.exec e pc s).map (state e.width) := by
  have hn : e.n < 2 ^ e.width := l.words _ (by simp [layout,registers])
  have x : op.left.get s < 2 ^ e.width := l.words _ (by simp [layout,Instr.temps])
  have y : op.right.get s < 2 ^ e.width := l.words _ (by simp [layout,Instr.temps])
  have here : pc < 2 ^ e.width := ok.addresses pc (.inr (Nat.le_of_lt ok.inside))
  cases op with
  | mov dst a =>
    simp only [exec,Instr.exec,Option.map_some,state,get_pack (e := e) ok.file,
      put_pack (e := e) ok.file,BitVec.ofNat_add]
    rfl
  | «calc» dst op a b =>
    simp only [Instr.left,Instr.right] at x y
    simp only [exec,Instr.exec,Option.map_some,state,get_pack (e := e) ok.file,
      alu_pack _ _ hn x y,put_pack (e := e) ok.file,BitVec.ofNat_add]
    rfl
  | zero a skip =>
    simp only [Instr.left] at x
    simp only [exec,Instr.exec,Option.map_some,state,get_pack (e := e) ok.file,zero_iff x]
    split <;> simp only [BitVec.ofNat_add] <;> rfl
  | back offset =>
    have off : offset < 2 ^ e.width := l.words _ (by simp [layout,Instr.encode])
    simp only [exec,Instr.exec,Option.map_some,state,satSub_pack here off]
  | halt => rfl

theorem step_eq (ok : Stored e pc s memory) :
    step (query e.same) (BitVec.ofNat e.width e.n) (image e.width e.rom)
        (BitVec.ofNat e.width pc) (pack e.width s) =
      (VM.step e pc s).map (state e.width) := by
  obtain ⟨op,l⟩ := ok.loaded
  have here : pc < 2 ^ e.width := ok.addresses pc (.inr (Nat.le_of_lt ok.inside))
  have row : (op.encode.map (BitVec.ofNat e.width)).map BitVec.toNat = op.encode := by
    apply Vector.ext
    intro i hi
    rw [Vector.getElem_map,Vector.getElem_map]
    apply unpack
    have mem := Vector.mem_toList_iff.mpr (Vector.mem_iff_getElem.mpr
      (show ∃ j, ∃ h : j < 8, op.encode[j] = op.encode[i] from ⟨i,hi,rfl⟩))
    exact l.words _ (by simp [layout,mem])
  simp only [step,unpack here,image,Array.getElem?_map,l.row,Option.map_some,
    Option.bind_some,row,decode_encode,VM.step,l.fetched,exec_eq ok l]

end Leftmost.RAM.VM.Bits

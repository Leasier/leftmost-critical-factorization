import RAMVMSafetyAccess

/-!
# Accounting for every writable word

The data bank has `d` cells. The fixed allowance is 24 words, comprising
nine control and scratch words, eight words for the fetched instruction,
and seven transient values. The transient values are the operands, two
checked symbol indices, a destination address, a result, and the fall-
through address. The final branch address replaces the PC. ALU results
are word operations with the truncation specified in `Machine.alu`.

`layout` is a simultaneous accounting of these locations. It is not a
copy operation of the machine. The observer's time index and the proof
of the execution are external.
-/

namespace Leftmost.RAM.VM

open Machine

variable {d pc v memory : Nat} {e : Env} {s : File d} {op : Instr}

def registers (e : Env) (pc : Nat) (s : File d) : Vector Nat 9 :=
  #v[pc,s.i,s.j,s.rem,s.tmp,e.n,d,e.width,e.rom.size]

def Instr.temps (e : Env) (pc : Nat) (s : File d) (op : Instr) : Vector Nat 7 :=
  let x := op.left.get s
  let y := op.right.get s
  #v[x,y,idx e.n x,idx e.n y,(op.target s).getD 0,op.value e s,pc+1]

def layout (e : Env) (pc : Nat) (s : File d) (op : Instr) :=
  s.mem.toList ++ (registers e pc s).toList ++ op.encode.toList ++ (op.temps e pc s).toList

theorem layout_length (e : Env) (pc : Nat) (s : File d) (op : Instr) :
    (layout e pc s op).length = d + 24 := by
  simp [layout]

private theorem fits_index {n k i : Nat} (fit : Fits n k i) : Fits n k (idx n i) := by
  unfold idx
  split
  · exact fit
  · exact fits_zero _ _

theorem FileFits.registers (h : FileFits e.n e.k s) (code : ImageFits e d)
    (inside : pc < e.rom.size) (mem : v ∈ (VM.registers e pc s).toList) : Fits e.n e.k v := by
  change v ∈ [pc,s.i,s.j,s.rem,s.tmp,e.n,d,e.width,e.rom.size] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact code.high (by omega)
  · exact h.i
  · exact h.j
  · exact h.rem
  · exact h.tmp
  · exact code.length
  · exact code.low (by omega)
  · exact code.width
  · exact code.high (Nat.le_add_right _ _)

theorem FileFits.temps (h : FileFits e.n e.k s) (code : ImageFits e d)
    (fetched : e.rom[pc]? = some op) (mem : v ∈ (op.temps e pc s).toList) :
    Fits e.n e.k v := by
  obtain ⟨inside,_⟩ := Array.getElem?_eq_some_iff.mp fetched
  have lim := fits_below (code.code fetched) (Nat.le_add_left _ _)
  have l := h.get op.left (fits_below lim op.operands.1)
  have r := h.get op.right (fits_below lim op.operands.2)
  change v ∈ [op.left.get s, op.right.get s,idx e.n (op.left.get s),idx e.n (op.right.get s),
    (op.target s).getD 0,op.value e s,pc+1] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact l
  · exact r
  · exact fits_index l
  · exact fits_index r
  · exact h.target lim
  · exact h.value lim
  · exact code.high (by omega)

theorem FileFits.layout (h : FileFits e.n e.k s) (code : ImageFits e d)
    (fetched : e.rom[pc]? = some op) (mem : v ∈ VM.layout e pc s op) : Fits e.n e.k v := by
  obtain ⟨inside,_⟩ := Array.getElem?_eq_some_iff.mp fetched
  simp only [VM.layout,List.mem_append] at mem
  rcases mem with ((a | b) | c) | t
  · obtain ⟨i,hi,rfl⟩ := Vector.mem_iff_getElem.mp (Vector.mem_toList_iff.mp a)
    exact h.mem i hi
  · exact h.registers code inside b
  · exact code.fields fetched c
  · exact h.temps code fetched t

/-- The program counter selects one of the fixed eight-word rows.
Every requested data address names a physical cell. All words used
or produced by this instruction fit the prescribed width. -/
structure Loaded (e : Env) (pc : Nat) (s : File d) (op : Instr) : Prop where
  fetched : e.rom[pc]? = some op
  row : (image e.rom)[pc]? = some op.encode
  count : (layout e pc s op).length = d+24
  words : ∀ v ∈ layout e pc s op, Fits e.n e.k v
  operands : (op.reads s).length ≤ 2
  access : op.InBounds s
  reads : ∀ j ∈ op.reads s, Fits e.n e.k j
  target : Fits e.n e.k ((op.target s).getD 0)
  letters : ∀ i j, op.letters e.n s = some (i,j) → i < e.n ∧ j < e.n
  next : Fits e.n e.k (op.nextPC pc s)

structure Stored (e : Env) (pc : Nat) (s : File d) (memory : Nat) : Prop where
  file : FileFits e.n e.k s
  inside : pc < e.rom.size
  total : (d+24)*e.k ≤ memory
  addresses : ∀ j, j ≤ d+24 ∨ j ≤ e.rom.size → Fits e.n e.k j
  program : ∀ i, ∀ hi : i < (image e.rom).size, ∀ j, ∀ hj : j < 8,
    Fits e.n e.k (image e.rom)[i][j]
  loaded : ∃ op, Loaded e pc s op

theorem FileFits.stored (h : FileFits e.n e.k s) (code : ImageFits e d)
    (fetched : e.rom[pc]? = some op) (access : op.InBounds s) :
    Stored e pc s ((d+24)*e.k) := by
  obtain ⟨inside,_⟩ := Array.getElem?_eq_some_iff.mp fetched
  have lim := fits_below (code.code fetched) (Nat.le_add_left _ _)
  refine ⟨h,inside,Nat.le_refl _,?_,code.image,op,fetched,?_,layout_length _ _ _ _,
    fun _ => h.layout code fetched,op.read_count _,access,fun _ => h.reads lim,h.target lim,
    fun _ _ => Instr.letter_bounds,code.nextPC s fetched⟩
  · intro j hj
    rcases hj with a|b
    · exact code.low a
    · exact code.high (by omega)
  · rw [image,Array.getElem?_map,fetched]
    rfl

end Leftmost.RAM.VM

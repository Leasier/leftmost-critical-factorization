import RAMVMSafetyROM

/-!
# Width preservation for the register machine

The instruction bound includes literal operands and all direct
addresses. Indirect addresses come from `i` or `j`, whose values satisfy
the same word bound. Moves need no implicit truncation. ALU writes are
already truncated by the instruction semantics.
-/

namespace Leftmost.RAM.VM

open Machine

variable {n k d pc i v : Nat} {e : Env} {op : Instr} {s : File d}

theorem fits_below {x y : Nat} (h : Fits n k x) (le : y ≤ x) : Fits n k y :=
  Nat.lt_of_le_of_lt le h

theorem fits_zero (n k : Nat) : Fits n k 0 := Nat.two_pow_pos _

structure ImageFits (e : Env) (d : Nat) : Prop where
  bound : Fits e.n e.k (staticLimit d e.rom)
  length : Fits e.n e.k e.n
  width : Fits e.n e.k e.width

theorem image_fits (same : Nat → Nat → Bool) (n k d : Nat) (rom : ROM) :
    ImageFits ⟨same,n,multiplier k d rom,rom⟩ d := by
  refine ⟨fits_static (Nat.le_refl _),?_,Nat.lt_two_pow_self⟩
  have hn : Fits n 1 n := by
    rw [Fits,Nat.one_mul]
    by_cases z : n = 0
    · simp [z]
    · exact (Nat.log2_lt z).mp (Nat.lt_succ_self _)
  exact hn.mono (show 1 ≤ multiplier k d rom by unfold multiplier; omega)

theorem ImageFits.low (h : ImageFits e d) (le : i ≤ d+24) : Fits e.n e.k i :=
  fits_below h.bound (Nat.le_trans le (Nat.le_max_left _ _))

theorem ImageFits.high (h : ImageFits e d) (le : i ≤ e.rom.size + largest e.rom) :
    Fits e.n e.k i :=
  fits_below h.bound (Nat.le_trans le (Nat.le_max_right _ _))

theorem ImageFits.code (h : ImageFits e d) (fetched : e.rom[pc]? = some op) :
    Fits e.n e.k (e.rom.size + op.limit) := by
  obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp fetched
  exact h.high (Nat.add_le_add_left (limit_le hi) _)

theorem ImageFits.fields (h : ImageFits e d) (fetched : e.rom[pc]? = some op)
    (mem : v ∈ op.encode.toList) : Fits e.n e.k v := by
  have := op.fields mem
  by_cases small : v ≤ 13
  · exact h.low (by omega)
  exact fits_below (h.code fetched) (by omega)

theorem ImageFits.image (h : ImageFits e d) (pc : Nat) (hi : pc < (VM.image e.rom).size)
    (j : Nat) (hj : j < 8) : Fits e.n e.k (VM.image e.rom)[pc][j] := by
  have here : pc < e.rom.size := by rwa [image_size] at hi
  unfold VM.image at hi ⊢
  rw [Array.getElem_map]
  exact h.fields (Array.getElem?_eq_getElem here)
    (Vector.mem_toList_iff.mpr (Vector.mem_iff_getElem.mpr ⟨j,hj,rfl⟩))

theorem FileFits.read (h : FileFits n k s) (i : Nat) : Fits n k (VM.read s.mem i) := by
  by_cases inside : i < d
  · rw [VM.read,Vector.getElem?_eq_getElem inside]
    exact h.mem i inside
  · rw [VM.read,Vector.getElem?_eq_none (Nat.le_of_not_gt inside)]
    exact fits_zero _ _

theorem FileFits.get (h : FileFits n k s) (x : Arg) (immediate : Fits n k x.payload) :
    Fits n k (x.get s) := by
  cases x with
  | lit => exact immediate
  | cell | source => exact h.read _
  | i => exact h.i
  | j => exact h.j
  | rem => exact h.rem
  | tmp => exact h.tmp

theorem FileFits.write (h : FileFits n k s) (i : Nat) (hv : Fits n k v) :
    FileFits n k {s with mem := VM.write s.mem i v} := by
  refine ⟨?_,h.i,h.j,h.rem,h.tmp⟩
  intro j hj
  simp only [VM.write]
  split
  · rw [Vector.getElem_set]
    split
    · exact hv
    · exact h.mem j hj
  · exact h.mem j hj

theorem FileFits.put (h : FileFits n k s) (dst : Dest) (val : Fits n k v) :
    FileFits n k (dst.put s v) := by
  cases dst with
  | cell | sink => exact h.write _ val
  | i => exact ⟨h.mem,val,h.j,h.rem,h.tmp⟩
  | j => exact ⟨h.mem,h.i,val,h.rem,h.tmp⟩
  | rem => exact ⟨h.mem,h.i,h.j,val,h.tmp⟩
  | tmp => exact ⟨h.mem,h.i,h.j,h.rem,val⟩

def Instr.value (e : Env) (s : File d) : Instr → Nat
  | .mov _ x => x.get s
  | .calc _ b x y => alu e.same e.n e.width b (x.get s) (y.get s)
  | _ => 0

def Instr.after (e : Env) (s : File d) (op : Instr) :=
  match op.dst with
  | some dest => dest.put s (op.value e s)
  | none => s

def Instr.nextPC (pc : Nat) (s : File d) : Instr → Nat
  | .zero x skip => if x.get s = 0 then pc+1+skip else pc+1
  | .back offset => pc-offset
  | _ => pc+1

theorem Instr.effects {q : Nat} {u : File d} (act : op.exec e pc s = some (q,u)) :
    op.nextPC pc s = q ∧ op.after e s = u := by
  cases op <;> simp [exec] at act <;> exact act

theorem Instr.operands (op : Instr) :
    op.left.payload ≤ op.limit ∧ op.right.payload ≤ op.limit := by
  cases op <;> simp [left,right,limit,Arg.payload] <;> omega

theorem FileFits.value (h : FileFits e.n e.k s) (ok : Fits e.n e.k op.limit) :
    Fits e.n e.k (op.value e s) := by
  cases op with
  | mov dst x => exact h.get x (fits_below ok (Nat.le_max_right _ _))
  | «calc» => exact Nat.mod_lt _ (Nat.two_pow_pos _)
  | zero | back | halt => exact fits_zero _ _

theorem FileFits.after (h : FileFits e.n e.k s) (ok : Fits e.n e.k op.limit) :
    FileFits e.n e.k (op.after e s) := by
  unfold Instr.after
  split
  · exact h.put _ (h.value ok)
  · exact h

theorem ImageFits.nextPC (h : ImageFits e d) (s : File d) (fetched : e.rom[pc]? = some op) :
    Fits e.n e.k (op.nextPC pc s) := by
  obtain ⟨inside,_⟩ := Array.getElem?_eq_some_iff.mp fetched
  apply fits_below (h.code fetched)
  cases op <;> simp only [Instr.nextPC,Instr.limit] <;> try omega
  split <;> omega

theorem FileFits.step {q : Nat} {u : File d} (h : FileFits e.n e.k s)
    (ok : ImageFits e d) (run : VM.step e pc s = some (q,u)) : FileFits e.n e.k u := by
  unfold VM.step at run
  cases found : e.rom[pc]? with
  | none => rw [found] at run; contradiction
  | some op =>
    rw [found] at run
    have act : op.exec e pc s = some (q,u) := run
    rw [← (Instr.effects act).2]
    exact h.after (fits_below (ok.code found) (Nat.le_add_left _ _))

end Leftmost.RAM.VM

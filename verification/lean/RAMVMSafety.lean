import RAMVMSafetyStore

/-!
# Time, storage and genuine termination of the word VM

The unit is one fixed-format instruction. A fetch selects a single
eight-word ROM row. It needs at most two data inputs, at most one
data destination, and at most one ALU operation or symbol comparison.
There is a separate time unit for fetching and recognizing `halt`.
The fuel and the total length of the run are external observations.

A failed out-of-range fetch would return `none`. The certificate
requires an actual halt instruction, and every successful prefix,
including the final observation, has an in-range program counter.
The execution path also certifies every direct and indirect data
access, so no memory operation uses an out-of-range fallback.
-/

namespace Leftmost.RAM.VM

variable {d k n t pc q : Nat} {e : Env} {s a : File d} {ys : List Nat}

/-- Execute using only the fixed-width instruction image. The dummy
ROM in the ALU environment is never accessed. -/
def encodedStep (same : Nat → Nat → Bool) (n k : Nat) (rom : Array Record)
    (pc : Nat) (s : File d) : Option (Nat × File d) :=
  (rom[pc]?.map decode).bind (Instr.exec ⟨same,n,k,#[]⟩ pc s)

def encodedRun (same : Nat → Nat → Bool) (n k : Nat) (rom : Array Record) :
    Nat → Nat → File d → Option (Nat × File d)
  | 0, pc, s => some (pc,s)
  | t+1, pc, s => (encodedStep same n k rom pc s).bind fun r =>
    encodedRun same n k rom t r.1 r.2

theorem encodedStep_eq (e : Env) (pc : Nat) (s : File d) :
    encodedStep e.same e.n e.k (image e.rom) pc s = step e pc s := by
  rw [encodedStep,fetch_image,step]
  cases e.rom[pc]? with
  | none => rfl
  | some op => cases op <;> rfl

theorem encodedRun_eq (e : Env) (t pc : Nat) (s : File d) :
    encodedRun e.same e.n e.k (image e.rom) t pc s = run e t pc s := by
  induction t generalizing pc s with
  | zero => rfl
  | succ t ih =>
    rw [encodedRun,encodedStep_eq,run]
    cases step e pc s with
    | none => rfl
    | some r => exact ih _ _

/-- The result occupies actual cells, including the length at address
zero. The stored certificate covers every observed state, and rules
out observations beyond the terminal one. -/
structure Halts (e : Env) (s : File d) (ys : List Nat) (time memory : Nat) : Prop where
  room : ys.length < d
  execution : ∃ steps pc a, steps+1 ≤ time ∧ run e steps 0 s = some (pc,a) ∧
    e.rom[pc]? = some .halt ∧ step e pc a = none ∧ Tuple a.mem 0 ys ∧
    ∀ i q b, run e i 0 s = some (q,b) → i ≤ steps ∧ Stored e q b memory

private theorem prefix_safe (env : ImageFits e d) (ok : FileFits e.n e.k s)
    (path : Path e pc s q a t) (stop : e.rom[q]? = some .halt) :
    ∀ i p b, run e i pc s = some (p,b) → i ≤ t ∧ Stored e p b ((d+24)*e.k) := by
  induction path with
  | done =>
    intro i p b obs
    cases i with
    | zero =>
      rw [run] at obs
      cases obs
      exact ⟨Nat.le_refl _,ok.stored env stop (by check_ports)⟩
    | succ i => simp [run,step,stop,Instr.exec] at obs
  | @next pc s q u _ _ _ _ fetch access act _ ih =>
    have move : step e pc s = some (q,u) := by rw [step,fetch]; exact act
    intro i p b obs
    cases i with
    | zero =>
      rw [run] at obs
      cases obs
      exact ⟨Nat.zero_le _,ok.stored env fetch access⟩
    | succ i =>
      rw [run,move] at obs
      obtain ⟨le,safe⟩ := ih (ok.step env move) stop i p b obs
      exact ⟨Nat.succ_le_succ le,safe⟩

theorem halts {d k n t pc : Nat} {same : Nat → Nat → Bool} {rom : ROM}
    {s a : File d} {ys : List Nat}
    (x : Runs ⟨same,n,multiplier k d rom,rom⟩ 0 s pc a t)
    (stop : rom[pc]? = some .halt) (out : Tuple a.mem 0 ys)
    (ok : FileFits n (multiplier k d rom) s) (room : ys.length < d) :
    Halts ⟨same,n,multiplier k d rom,rom⟩ s ys (t+1) (space k d rom) := by
  obtain ⟨steps,bound,path⟩ := x
  refine ⟨room,steps,pc,a,Nat.succ_le_succ bound,path.run_eq,stop,?_,out,
    prefix_safe (image_fits same n k d rom) ok path stop⟩
  simp [step,stop,Instr.exec]

theorem Halts.mono {time memory u m : Nat} (x : Halts e s ys time memory)
    (timeLe : time ≤ u) (memLe : memory ≤ m) : Halts e s ys u m := by
  obtain ⟨steps,pc,a,limit,done,stop,halt,out,all⟩ := x.execution
  refine ⟨x.room,steps,pc,a,Nat.le_trans limit timeLe,done,stop,halt,out,?_⟩
  intro i q b obs
  obtain ⟨le,h⟩ := all i q b obs
  exact ⟨le,{h with total := Nat.le_trans h.total memLe}⟩

theorem Tuple.unique {m : Mem d} {base : Nat} {xs : List Nat}
    (a : Tuple m base xs) (b : Tuple m base ys) : xs = ys :=
  List.ext_getElem (a.length.symm.trans b.length)
    (fun j hj hk => (a.data j hj).symm.trans (b.data j hk))

theorem Halts.unique {time memory u m : Nat} {xs : List Nat}
    (h : Halts e s xs time memory) (g : Halts e s ys u m) : xs = ys := by
  obtain ⟨i,p,a,_,first,_,_,out,seen⟩ := h.execution
  obtain ⟨j,q,b,_,last,_,_,ans,other⟩ := g.execution
  have eq := Nat.le_antisymm (other _ _ _ first).1 (seen _ _ _ last).1
  rw [eq,last] at first
  cases first
  exact out.unique ans

/-- The halt row, observed result and bounds also hold for the raw
instruction image. No out-of-bounds default is used for the answer. -/
theorem Halts.encoded {time memory : Nat} (h : Halts e s ys time memory) :
    ∃ steps pc a, steps+1 ≤ time ∧
      encodedRun e.same e.n e.k (image e.rom) steps 0 s = some (pc,a) ∧
      (image e.rom)[pc]? = some Instr.halt.encode ∧
      a.mem[0]? = some ys.length ∧
      (∀ j, ∀ hj : j < ys.length, a.mem[1+j]? = some ys[j]) ∧
      ∀ i q b, encodedRun e.same e.n e.k (image e.rom) i 0 s = some (q,b) →
        i ≤ steps ∧ Stored e q b memory := by
  obtain ⟨t,p,b,bound,done,stop,_,out,seen⟩ := h.execution
  have room := h.room
  refine ⟨t,p,b,bound,by rw [encodedRun_eq]; exact done,?_,?_,?_,?_⟩
  · rw [image,Array.getElem?_map,stop]
    rfl
  · have pos : 0 < d := by omega
    have len := out.length
    rw [read,Vector.getElem?_eq_getElem pos] at len
    rw [Vector.getElem?_eq_getElem pos]
    exact congrArg some len
  · intro j hj
    have addr : 1+j < d := by omega
    have word := out.data j hj
    rw [Nat.zero_add,read,Vector.getElem?_eq_getElem addr] at word
    rw [Vector.getElem?_eq_getElem addr]
    exact congrArg some word
  · intro i q a obs
    rw [encodedRun_eq] at obs
    exact seen _ _ _ obs

end Leftmost.RAM.VM

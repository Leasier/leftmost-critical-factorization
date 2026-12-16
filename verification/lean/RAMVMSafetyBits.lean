import RAMVMSafetyBitStep

/-!
# Execution over finite words

For every observation time the finite register machine simulates the
corresponding execution in the natural-number model. It fetches an
actual halt record, and the output can be read back in full by taking
the unsigned values of physical cells.
-/

namespace Leftmost.RAM.VM

namespace Bits

variable {w d memory pc : Nat} {e : Env} {s : VM.File d}

def run (same : BitVec w → BitVec w → Bool) (n : BitVec w) (rom : Array (Row w)) :
    Nat → BitVec w → File w d → Option (BitVec w × File w d)
  | 0, pc, s => some (pc,s)
  | t+1, pc, s => (step same n rom pc s).bind fun r => run same n rom t r.1 r.2

theorem run_eq (safe : ∀ i q b, VM.run e i pc s = some (q,b) → Stored e q b memory)
    (t : Nat) :
    run (query e.same) (BitVec.ofNat e.width e.n) (image e.width e.rom)
        t (BitVec.ofNat e.width pc) (pack e.width s) =
      (VM.run e t pc s).map (state e.width) := by
  induction t generalizing pc s with
  | zero => rfl
  | succ t ih =>
    rw [run,step_eq (safe 0 _ _ rfl),VM.run]
    cases move : VM.step e pc s with
    | none => rfl
    | some r =>
      apply ih (pc := r.1) (s := r.2)
      intro i q b obs
      exact safe (i+1) q b (by rw [VM.run,move]; exact obs)

theorem read_pack (ok : FileFits e.n e.k s) {i v : Nat} (hi : i < d) (hv : read s.mem i = v) :
    ((pack e.width s).mem[i]?).map BitVec.toNat = some v := by
  rw [read,Vector.getElem?_eq_getElem hi] at hv
  simp only [pack,Vector.getElem_map,Vector.getElem?_eq_getElem hi,Option.map_some]
  rw [unpack (show s.mem[i] < 2 ^ e.width from ok.mem i hi)]
  exact congrArg some hv

structure Halts (e : Env) (s : VM.File d) (ys : List Nat) (time memory : Nat) : Prop where
  room : ys.length < d
  total : (d+24)*e.k ≤ memory
  execution : ∃ steps pc a, steps+1 ≤ time ∧
    run (query e.same) (BitVec.ofNat e.width e.n) (image e.width e.rom)
      steps (0#e.width) (pack e.width s) = some (pc,a) ∧
    (image e.width e.rom)[pc.toNat]? = some (Instr.halt.encode.map (BitVec.ofNat e.width)) ∧
    step (query e.same) (BitVec.ofNat e.width e.n) (image e.width e.rom) pc a = none ∧
    (a.mem[0]?).map BitVec.toNat = some ys.length ∧
    (∀ j, ∀ hj : j < ys.length, (a.mem[1+j]?).map BitVec.toNat = some ys[j]) ∧
    ∀ i q b, run (query e.same) (BitVec.ofNat e.width e.n) (image e.width e.rom)
      i (0#e.width) (pack e.width s) = some (q,b) →
      i ≤ steps ∧ ∃ p u, VM.run e i 0 s = some (p,u) ∧
        q = BitVec.ofNat e.width p ∧ b = pack e.width u ∧ Stored e p u memory

end Bits

open Bits in
theorem Halts.bits {d time memory : Nat} {e : Env} {s : File d} {ys : List Nat}
    (h : Halts e s ys time memory) : Bits.Halts e s ys time memory := by
  obtain ⟨t,p,a,bound,done,stop,halt,out,seen⟩ := h.execution
  have final := (seen _ _ _ done).2
  have here : p < 2 ^ e.width := final.addresses p (.inr (Nat.le_of_lt final.inside))
  have eq := Bits.run_eq (e := e) (pc := 0) (s := s) (memory := memory)
    (fun i q b obs => (seen i q b obs).2)
  have room := h.room
  refine ⟨room,final.total,t,BitVec.ofNat e.width p,pack e.width a,bound,?_,?_,?_,
    read_pack (e := e) final.file (by omega) out.length,?_,?_⟩
  · rw [eq,done]
    rfl
  · rw [unpack here,Bits.image,Array.getElem?_map,VM.image,Array.getElem?_map,stop]
    rfl
  · rw [Bits.step_eq final,halt]
    rfl
  · intro j hj
    exact read_pack (e := e) final.file (by omega) (out.data j hj)
  · intro i q b obs
    rw [eq] at obs
    cases r : VM.run e i 0 s with
    | none => rw [r] at obs; contradiction
    | some z =>
      rcases z with ⟨u,v⟩
      rw [r] at obs
      cases obs
      have safe := seen _ _ _ r
      exact ⟨safe.1,u,v,rfl,rfl,rfl,safe.2⟩

end Leftmost.RAM.VM

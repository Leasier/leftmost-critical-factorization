import RAMFinal
import RAMMachineExamples
import RAMCandidateExamples

/-!
# Executing both machines

The register-machine tests fetch and decode eight finite words per
instruction and use `Bits.step` on the full compiled ROM. Timeouts and
peak counters belong to the harness. An invalid fetch, a wrong halt
row or a missing output cell fails the test.
-/
open Leftmost Leftmost.RAM Leftmost.RAM.Machine

private def checkStack (p : Program) (xs : Array Nat) (expected : List Nat) : IO Unit := do
  let n := xs.size
  let cfg := p.config (fun i j => xs[i]! == xs[j]!) n
  let mut state := start p.code [n]
  let mut peak := state.live
  for steps in [:10000000] do
    match cfg.step state with
    | some s =>
      state := s
      peak := max peak s.live
    | none =>
      match state with
      | ⟨.ret,answer,[],[],[]⟩ =>
        unless answer == expected && steps ≤ p.rate*2*n && peak ≤ slots p.k p.code do
          throw (IO.userError s!"Unexpected stack result {answer}, {steps} steps, peak {peak}")
        IO.println s!"Stack, length {n}, output {answer}, {steps} steps, peak {peak} cells."
        return
      | _ => throw (IO.userError "Invalid stack machine stop")
  throw (IO.userError "Stack machine regression exceeded its test budget")

open Leftmost.RAM.VM in
private def observe {w d : Nat} (same : BitVec w → BitVec w → Bool)
    (n : BitVec w) (rom : Array (Bits.Row w)) :
    Nat → BitVec w → Bits.File w d → Nat → Option (Bits.File w d × Nat)
  | 0, _, _, _ => none
  | fuel+1, pc, s, ticks =>
    if pc.toNat + 1 = rom.size then
      if rom[pc.toNat]? == some (Instr.halt.encode.map (BitVec.ofNat w)) &&
          (Bits.step same n rom pc s).isNone then some (s,ticks+1)
      else none
    else
      (Bits.step same n rom pc s).bind fun r => observe same n rom fuel r.1 r.2 (ticks+1)

private def checkWords (a : VM.Executable) (xs : Array Nat) (expected : List Nat) : IO Unit := do
  let n := xs.size
  let w := a.scale * (n.log2+1)
  let rom := VM.Bits.image w a.rom
  let start := VM.Bits.pack w (VM.initial a.data [n])
  let same := fun i j : BitVec w => xs[i.toNat]! == xs[j.toNat]!
  let some (out,ticks) := observe same (BitVec.ofNat w n) rom 10000000 0 start 0
    | throw (IO.userError "Instruction timeout or invalid halt")
  let fields := expected.length :: expected
  for j in [:fields.length] do
    unless (out.mem[j]?).map BitVec.toNat == fields[j]? do
      throw (IO.userError s!"Unexpected output register {j} on {xs}")
  unless ticks ≤ a.linear*n && (a.data+24)*a.scale ≤ a.workspace do
    throw (IO.userError "Machine budget exceeded")
  IO.println s!"BitVec, length {n}, output {expected}, {ticks} instructions including halt."

/-- Check both the zero-divisor convention and the word-size boundaries. -/
private def checkALU : IO Unit := do
  let mut tests := 0
  for w in [:6] do
    for op in [Bin.add,.sub,.mul,.div,.mod,.min,.max,.eq,.lt,.le,.shl,.shr,.band,.sym] do
      for n in [0,1,2^w-1] do
        for a in [:2^w] do
          for b in [:2^w] do
            let same := fun i j : Nat => i%2 == j%2
            let bits := VM.Bits.alu (VM.Bits.query same) (BitVec.ofNat w n)
              op (BitVec.ofNat w a) (BitVec.ofNat w b)
            let goal := alu same (BitVec.ofNat w n).toNat w op a b
            unless bits.toNat == goal do
              throw (IO.userError s!"ALU disagreement on {repr op}, width {w}, operands {a}, {b}")
            tests := tests+1
  IO.println s!"Checked {tests} finite-word ALU cases."

def main : IO Unit := do
  checkALU
  let p := Solver.program
  let a := Solver.executable
  IO.println s!"Tuple program, {nodeCount p.code} nodes, depth {depth p.code}, capacity {p.k}."
  IO.println s!"ROM, {a.rom.size} rows, {a.data} data cells, width multiplier {a.scale}."
  IO.println s!"Time coefficient {a.linear}, space budget {a.workspace} index words."
  for (xs,expected) in [(#[42],[1,0]),(#[1,1,1],[1,0]),(#[0,0,1,0,1,1],[6,2]),
      (#[7,7,3,3,7,3,3,7,3,7,7,7],[10,7])] do
    checkStack p xs expected
    checkWords a xs expected
  checkStack Solver.cutProgram #[9,9,3,9,3,3] [2]
  checkWords Solver.cutExecutable #[9,9,3,9,3,3] [2]

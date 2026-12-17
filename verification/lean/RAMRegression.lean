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

/-- Exercise the compiler on arbitrary input tuples and dirty scratch space.
An unused field is all ones, so a bad length check cannot pass as zero. -/
private def checkBlock (k : Nat) (p : Code) (input expected : List Nat)
    (fuel : Nat := 300) : IO Unit := do
  let rom := VM.assemble k p
  let d := VM.cells k p
  let n := 3
  let w := VM.multiplier k d rom * (n.log2+1)
  let dirty := 2^w - 1
  let fields := input.length :: input
  let init : VM.File d := {
    mem := Vector.ofFn (fun j => (fields[j.val]?).getD dirty)
    i := dirty, j := dirty, rem := dirty, tmp := dirty }
  let some (out,_) := observe (fun i j => i == j) (BitVec.ofNat w n)
      (VM.Bits.image w rom) fuel 0 (VM.Bits.pack w init) 0
    | throw (IO.userError s!"Invalid halt or timeout on {repr p} with {input}")
  let want := expected.length :: expected
  for j in [:want.length] do
    unless (out.mem[j]?).map BitVec.toNat == want[j]? do
      throw (IO.userError s!"Unexpected cell {j} on {repr p} with {input}")

private def checkCompiler : IO Unit := do
  let field := fun j => Code.seq (.prim (.drop j)) (.prim (.take 1))
  -- A direct projection takes at most two instructions plus the halt.
  checkBlock 0 (field 0) [] [] 2
  checkBlock 4 (field 4) [1,2,3,0] [] 2
  checkBlock 4 (field 2) [1] [] 3
  checkBlock 4 (field 3) [0,1,2,3] [3] 3
  -- The left fan must preserve the right result, including the literal.
  checkBlock 4 (.fan (.fan (field 1) (field 2)) (.fan (field 0) (.prim (.lit 3))))
    [1,0,2] [0,2,1,3]
  -- Run each arm out of place, then read the untouched argument.
  let choose := Code.cond (field 0) (.seq (.prim .id) (.prim (.drop 2))) (field 2)
  checkBlock 4 (.fan (field 1) choose) [1,3,0,2] [3,0,2]
  checkBlock 4 (.fan (field 1) choose) [0,3,2] [3,2]
  checkBlock 4 (.fan (.prim (.take 2)) (.prim (.bin .add))) [1,2,0] [1,2,3]
  -- The two back edges must skip the initial copy of [1,1,0,2].
  checkBlock 4 (.fan (field 3) (.loop (.prim .id))) [1,1,0,2] [2,2]
  IO.println "Checked compiler projections, saved tuples, branches and loop re-entry."

def main : IO Unit := do
  checkALU
  checkCompiler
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

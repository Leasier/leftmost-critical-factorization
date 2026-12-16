# The word-RAM theorem

[`Leftmost.word_ram_result`](RAMFinal.lean) fixes a program, a data
capacity `d`, a positive width multiplier `k` and two constants `c` and
`s`. For every nonempty word of length `n` the machine halts within
`c*n` instructions and uses at most `s` index words of writable space.
It returns the minimum global period `p` and the least critical cut `r`,
with `r < p`. [`Period` and `Critical`](Leftmost.lean) define the two
minimizations, including the endpoint cuts.

The quantifiers put all five choices before the alphabet, word, length
and comparison implementation. The alphabet can be infinite. The sole
assumption about the comparator `same` is that for `i,j < n` it returns
true exactly when the letters at `i` and `j` are equal.

## Running the program

Run the following from `verification/lean` with Lean 4.37.0 and Python 3.

```sh
python3 check.py --independent --stress
```

[`RAMRegression.lean`](RAMRegression.lean) loads
`Leftmost.RAM.Solver.executable`, interprets its encoded instructions
with [`VM.Bits.step`](RAMVMSafetyBitStep.lean) and checks each output
word. For example, the input `001011` returns `[6,2]`. A separate
`Solver.cutExecutable` returns only `[2]` on the same equality pattern.
[`findCut_word_ram`](RAMFinal.lean) relates this variant to `findCut?` on
nonempty arrays. The empty array case belongs to the array interface.

## What a step costs

Let `L = n.log2 + 1`. For positive `n` this equals `ceil(log₂(n+1))`.
Each physical word has `k*L` bits. The read-only program consists of
[eight-word records](RAMVMSafetyROM.lean). A program counter selects one
record. The instruction can move a word, compute a binary operation,
branch on zero, jump back or halt. Direct operands name cells. Indirect
operands use the source or destination cursor. Each instruction has at
most two data reads, one data write and one ALU operation. The final
fetch and recognition of `halt` cost one instruction.

[The ALU](RAMVMSafetyALU.lean) uses unsigned finite words. Addition and
multiplication wrap. Subtraction saturates at zero. Division by zero
returns zero and remainder by zero returns the dividend. The other
operations are min, max, comparisons, shifts, bitwise AND and symbol
equality. Shifting left by at least the word width gives zero. The symbol
instruction checks the indices before querying the read-only input.
These are constant-time operations in the word-RAM model, including
division, remainder and the comparison of two input symbols.

At entry the first tuple is `[n]`. Cell 0 holds its length 1 and cell 1
holds `n`. On return the same cells hold 2 and `p`, and cell 2 holds `r`.
[`VM.from_tuple`](RAMVMRun.lean) allows arbitrary representable values
in unused cells and scratch registers. The default initial state sets
them to zero. The run starts with the loaded program and the input
length. Compilation and the read-only input are outside the writable
store.

[`VM.Stored`](RAMVMSafetyStore.lean) accounts for the whole data bank
and 24 other words at every observation.

| Words | Contents |
| ---: | --- |
| `d` | All allocated tuple regions, including inactive cells and saved results |
| 9 | Program counter, four scratch registers, input length, capacity, word width and ROM length |
| 8 | Fetched instruction |
| 7 | Operands, checked symbol indices, destination address, result and fall-through address |

The state certificate includes the fetched record and a proof that
every requested data read and write is in bounds. The copy loop checks
both cursors before each transfer. Every program counter refers to a
valid record, including the final halt. The execution length, timeout
used by the tests and inductive proofs are external observations.

## How the proofs connect

1. [`RAMModel`](RAMModel.lean) defines finite tuple programs and their
   evaluations. [`Can`](RAMCalc.lean) contains actual code, its bound on
   tuple length and width, a time coefficient and a correctness proof.
   [`Impl.loop`](RAMTools.lean) uses a decreasing potential to pay for
   the body and the back edge. [`Can.save`](RAMQuerySave.lean) retains
   computed values in the argument tuple.
2. [`RAMGS`](RAMGS.lean) implements the equality-only streaming matcher.
   The [period](RAMQueryPeriod.lean), [repeated prefix](RAMQueryLongest.lean)
   and [local period](RAMQueryLocal.lean) programs use this implementation.
   [`RAMCandidate`](RAMCandidate.lean) builds candidate cells with a
   bounded grid loop. The [lookup](RAMCandidateTable.lean) loops preserve
   the first matching rank, including for repeated records.
3. [`RAMTransition`](RAMTransition.lean) combines extension, jump,
   source recovery, record creation and [table refresh](RAMPack.lean).
   [`RAMScan`](RAMScan.lean) charges the actual scan against its
   amortized potential. Its input fields are the length, period, number
   of levels, cut and packed table. The proof carries the correct answer
   and trace separately. [`RAMSolve`](RAMSolve.lean) composes all calls.
   The two `opaque` implementations have checked bodies and executable
   code. Opacity keeps elaboration of their clients small.
4. [`VM.simulate`](RAMVMCompiler.lean) compiles each evaluation to a
   sequence of [individual instructions](RAMVM.lean). Copies, drops
   and concatenations use a [forward loop](RAMVMCopyLoop.lean) with
   one data word transferred per pass. [`RAMVMControl`](RAMVMControl.lean)
   proves that the code preserves lower regions and reuses its own
   region on each back edge. Thus the register machine needs no dynamic
   call stack. [`RAMVMSize`](RAMVMSize.lean) bounds the static program
   length and number of simultaneous regions.
5. [`VM.Halts.bits`](RAMVMSafetyBits.lean) gives an execution with a
   finite-width program counter, ROM, registers and data cells. Each
   observable prefix corresponds to a certified prefix of the word
   machine. The theorem reads the result directly from the terminal
   cells. [`RAMFinal`](RAMFinal.lean) combines this with the source
   correctness theorem. The renaming in [`Tape.ofWord`](RAMMachineBridge.lean)
   serves only to transfer the proof to arbitrary alphabets.

An additional [stack machine](RAMMachine.lean) interprets the same
tuple program. [`machine_result`](RAMResult.lean) bounds that execution
including the return stack. Its independent execution path helps test
the compiler against a second machine with different storage choices.

## Interpreting the constants

For tuple capacity `K`, the compiler charges at most `41*(K+1)` machine
instructions per tuple evaluation step. A fan is the largest fixed
overhead. It has two copies, two joins and a length reset. If `T` is the
tuple program's time coefficient, its bound on this input is `T*(n+1)`.
For `n > 0`, including the halt gives `c = 2*41*(K+1)*T+1`. The static
allocation uses `d = regions(code)*(K+1)` cells and `s = (d+24)*k` index
words. The width multiplier also covers instruction fields and addresses,
even for a one-symbol input.

The regression prints the computed constants. The two-output program
in this version has 414,845 instruction rows, 13,392 data cells and a
width multiplier of 278. The conservative bounds are
`186986077410933739*n` instructions and 3,729,648 index words. These
constants come from worst-case composition and full-size allocation of
every region. For comparison, the actual finite-word execution on
`001011` takes 602,175 instructions including halt.

The [source work bound](Main.lean) of `7893000*n` uses normalized units.
The register-machine time bound above counts an execution of a specific
compiled program. Neither measures host running time, Lean heap use,
garbage collection, native code generation or the C++ checkers.

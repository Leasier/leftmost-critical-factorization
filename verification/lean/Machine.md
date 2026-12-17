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
   proves that the code preserves saved regions and reuses its own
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

## Compiling tuples

A tuple has a length word and up to `K` payload words. The compiler
records its source base, destination base and first free scratch address.
The destination can coincide with the source or lie above it without
overlap. [`Frame`](RAMVMCode.lean) protects all lower cells and any
saved values between the destination and the scratch area.

For a fan `(p, q)`, the compiler evaluates `q` in scratch first. It
then evaluates `p` at the destination, with its own scratch area starting
above the saved result of `q`. Both arms can read the same argument.
One append puts their results in the original order. A literal right
arm needs only a direct append. A conditional reads its test in scratch.
A loop entered out of place copies its input once, before the back edge.

The compiler recognizes `drop j` followed by `take 1`. If `j < K`, it
copies the addressed field and sets the output length to the result
of `j < length`. A copied word outside the current tuple is ignored
when this length is zero. If `j ≥ K`, the compiler emits just a length
reset. [`project_run`](RAMVMControl.lean) covers both cases, including
arbitrary initial contents of unused cells.

The source program tracks the number of fields separately from the
width of their values. In particular, the scan carries the packed table
in one field. [Table refresh](RAMPack.lean) uses the bound on the
unprocessed slots to show that shifting the accumulator and adding
the next slot still fit the existing 240-index-word budget.

## Interpreting the constants

For tuple capacity `K`, the compiler charges at most `12*K+7` instructions
per tuple evaluation step. The largest allowance covers a loop entry
copy (`6*K+5`) and the test, tag removal and back edge (`6*K+2`).
The body has its own charge. If `T` is the tuple program's time
coefficient, its bound on this input is `T*(n+1)`. For `n > 0`, including
the halt gives `c = 2*(12*K+7)*T+1`. The allocation uses
`d = regions(code)*(K+1)` cells and `s = (d+24)*k` index words. The
width multiplier `k` also covers instruction fields and addresses, even
for a one-symbol input.

For the two-output program, `K = k = 240`. There are 122,443 read-only
instruction rows and 26 tuple regions occupying 6,266 writable data cells.
The conservative bounds are `47191181818727675*n` instructions and
1,509,600 index words. The [regression](RAMRegression.lean) prints these
constants, checks small compiler examples with nonzero scratch data and
counts actual finite-word instructions through halt.

| Input | Period | Leftmost cut | Instructions |
| --- | ---: | ---: | ---: |
| `a` | 1 | 0 | 692 |
| `aaa` | 1 | 0 | 26,194 |
| `001011` | 6 | 2 | 110,679 |
| `aabbabbabaaa` | 10 | 7 | 419,513 |

The [source work bound](Main.lean) of `7893000*n` uses normalized units.
The register-machine time bound above counts an execution of a specific
compiled program. Neither measures host running time, Lean heap use,
garbage collection, native code generation or the C++ checkers.

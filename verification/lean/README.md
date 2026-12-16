# A verified leftmost critical cut

[`Leftmost.word_ram_result`](RAMFinal.lean) proves the manuscript's
algorithmic bound on an explicit register machine. One fixed program
works for every nonempty word over an arbitrary alphabet. It can
compare two symbols at valid indices. The result gives linear time,
constant extra words, the minimum period and the least critical cut.
The [machine proof](Machine.md) describes the instruction set, compiled
program and costs, including the halt instruction and all writable cells.

[`Leftmost.main_result`](Main.lean) is the source theorem. For any nonempty
word `w` of length `n` over a type with decidable equality, it proves that
`PrimitiveOps.period` computes the least global period `p` and
`TimedScan.solve` returns the least cut whose least local period is `p`.
The cut is below `p`. The theorem also bounds the solver's work and
workspace. It takes no hypothesized trace, matching oracle, period or
answer.

From this directory with Lean 4.37.0 and Python 3, run

```sh
python3 check.py --independent --stress
```

See the [verification instructions](../README.md#lean-proofs) for the
individual checks. The prelude is sufficient. No Lake packages are needed.

## Which function to use

- [`RAM.Solver.executable`](RAMFinal.lean) is the compiled program returning
  `[period, cut]`. [`RAMRegression.lean`](RAMRegression.lean) shows how to
  run its eight-word instruction records on [`BitVec` cells](RAMVMSafetyBitStep.lean).
  `oracle_word_ram` needs only an equality test on valid input indices.

- [`findCut?`](ReadOnly.lean) accepts an array. It returns `none` on an
  empty array and `some c` for the zero-based answer on a nonempty array.
  For example, `findCut? #[0, 0, 1, 0, 1, 1] = some 2`. Cut 4 is also
  critical. [`findCut_spec`](Main.lean) gives the correctness and resource
  statements directly for a nonempty array. [`findCut_correct`](ReadOnly.lean)
  permits a different alphabet if the equality pattern is preserved.
  [`findCut_word_ram`](RAMFinal.lean) relates the array result to a
  compiled program with a single output.
- [`TimedScan.solve w n`](Solve.lean) takes a read-only index function
  `w : Nat → α` and a length. It returns both `value` and `work`. This
  is the evaluator covered by the resource proofs.
- [`leftmostCut`](Step.lean) uses direct searches for the period queries
  and candidate occurrences. It supplies the reference scan for the
  refinements. [`solve_value`](Solve.lean) and [`Problem.follows`](Execution.lean)
  relate the costed evaluator to this scan.
- [`PrimitiveOps.standaloneLocal w n c`](StandaloneLocal.lean) computes
  one minimum local period without preprocessing. It first uses a
  sentinel for the global period. Only when a distance can extend past
  both ends does it compute the global period and continue at the same
  scale. The total work is at most `142*μ(c)`.

## Proof map

| Paper | Starting points | What to look for |
| --- | --- | --- |
| Section 2 | [Leftmost](Leftmost.lean), [Geometry](Geometry.lean), [Factorization](Factorization.lean) | Early critical cut, first external period after `k`, unbordered halves, gap, maximum crossing and containment |
| Section 3 | [Threshold](Threshold.lean), [Terminal](Terminal.lean) | First **positive** unbordered rotation, context-independent threshold and doubling |
| Section 4 | [Template](Template.lean), [NearDoubling](NearDoubling.lean) | Periodic `AAB` runs, short squares and the exact shared target and threshold |
| Section 5 | [Occurrences](Occurrences.lean), [Window](Window.lean), [Candidates](Candidates.lean), [CandidateWork](CandidateWork.lean) | Short-window progression, at most 56 anchors and 112 candidates, completeness and work |
| Section 6 | [Packing](Packing.lean), [Pending](Pending.lean), [TargetAvailability](TargetAvailability.lean) | Thirty-bit slots, exact rank recovery, quantized jump and target displacement |
| Section 7 | [Transition](Transition.lean), [PackedScan](PackedScan.lean), [Provenance](Provenance.lean) | All pending thresholds survive intervening jumps. Records have actual historical sources. The loop terminates at the first critical cut. |
| Section 8 | [Trace](Trace.lean), [Amortized](Amortized.lean), [Resources](Resources.lean) | Reuse on the actual execution, event-weight sum at most `64*p` and total grid changes |
| Section 9 | [Workspace](Workspace.lean), [ScanBuffers](ScanBuffers.lean), [PrimitiveSpace](PrimitiveSpace.lean), [QuerySpace](QuerySpace.lean) | Live numeric fields, nested calls, bounded candidate lists, in-range reads and refresh accumulators |
| Word-RAM model and main theorem | [RAMFinal](RAMFinal.lean), [RAMVMCompiler](RAMVMCompiler.lean), [RAMVMSafetyBits](RAMVMSafetyBits.lean) | Uniform finite code, instruction counts, fixed-width words, in-bounds memory accesses and total storage |
| Appendix A | [GSParse](GSParse.lean), [GSScan](GSScan.lean), [Probe](Probe.lean), [PeriodSearch](PeriodSearch.lean), [TwoStreamFold](TwoStreamFold.lean) | Equality-only streaming matcher, increasing distance reports and minimum period |
| Appendices B–C | [BlockMax](BlockMax.lean), [Longest](Longest.lean), [LocalSearch](LocalSearch.lean), [StandaloneLocal](StandaloneLocal.lean) | Capped block maximum, longest repeated prefix and local-period queries with and without preprocessing |

See the [boundary cases](Boundaries.md) for the precise cut intervals,
the distinction between ordinary skips and target jumps, and which
event determines the residual bound. Each case links to a proof or a
reproducible regression.

## Implementation and proof choices

- Occurrences in a short window are proved to form a progression by
  reflecting the middle of three overlapping occurrences. The two-stream
  query can then reflect indices and test membership in constant time.
  The solver reuses its global period in the both-external case.
- The pending search can stop at the unique near-doubling source. The
  refresh still clears all due fields and inserts the current event on a
  hit. Only the prefix covering due buckets and changed grid levels is
  rewritten.
- [`history`](PackedScan.lean) indexes the execution by cut, keeping the
  state unchanged over skipped cuts. It exists only in the proof. The
  segment argument splits at a maximum weight. In a short residual interval,
  bands starting at `floor(a/1024)` give at most ten large events. This
  yields an explicit linear bound without building a threshold chain.

## Source work and live data

`Timed.work` counts normalized word-RAM work. Loop iterations, comparisons,
and bounded record operations carry constant charges. Some searches charge
their full allowed interval even on an early return. The unit assumes
constant-time input indexing, symbol equality and arithmetic on a fixed
number of words, including shifts, division and remainder. A power of two
`2^j` in a scale or mask is the shift `1 <<< j`. The number of scales is
computed once. The evaluator reserves work for finding dyadic scales even
using successive shifts.

The matching backend is a fourth-power Galil–Seiferas variant. The
[preprocessing](GSParse.lean) and [alignment](GSScan.lean) loops count
their own ticks. For pattern length `h` and starts in `[lo,hi)`, set
`M = 2*h + (hi-lo) + 1` using natural subtraction. `GS.stream_spec`
bounds the matcher by `25*M` ticks. [`probe`](Probe.lean) adds one setup
tick and reserves one summary update per possible start, then divides by
26, rounding up. `probe_covers` proves this charge covers the actual
stream and all emitted updates. `probe_work` proves it is at most `M`.

The total bound of `7,893,000*n` normalized units is deliberately loose.
It includes preprocessing, all candidate constructions and reconstructions,
extensions, table maintenance and the final local-period query.

[`Workspace`](Main.lean) combines register and buffer bounds. A word has
`n.log2 + 1` bits. Eight 30-bit slots per scale require at most 240 words
for the table and another 240 for the refresh accumulator. The candidate
payload has at most 224 index words. A matcher frame has at most ten local
numeric registers, each bounded by nine words. Fixed request parameters,
tags and temporary fields are separate. The unbounded loops defined here
use tail calls. The list traversal in [`collect`](CandidateWork.lean) has
depth at most 56 for anchors and two for offsets.

The [register machine](Machine.md) realizes loops as backward jumps and
allocates fixed regions for nested calls. Its instruction and space
constants are computed separately from the normalized counts above.
The formalization excludes the Lean runtime, object headers, garbage
collection and wall-clock performance. The three C++ checkers have
their own [scope and test limits](../README.md).

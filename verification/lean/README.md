# A verified leftmost critical cut

[`Leftmost.main_result`](Main.lean) is the entry point. For any nonempty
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

- [`findCut?`](ReadOnly.lean) accepts an array. It returns `none` on an
  empty array and `some c` for the zero-based answer on a nonempty array.
  For example, `findCut? #[0, 0, 1, 0, 1, 1] = some 2`. Cut 4 is also
  critical. [`findCut_correct`](ReadOnly.lean) permits a different alphabet
  in the specification provided the equality pattern is preserved.
- [`TimedScan.solve w n`](Solve.lean) takes a read-only index function
  `w : Nat → α` and a length. It returns both `value` and `work`. This
  is the evaluator covered by the resource proofs.
- [`leftmostCut`](Step.lean) uses direct searches for the period queries
  and candidate occurrences. It supplies the reference scan for the
  refinements. [`solve_value`](Solve.lean) and [`Problem.follows`](Execution.lean)
  relate the costed evaluator to this scan.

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
| Appendix A | [GSParse](GSParse.lean), [GSScan](GSScan.lean), [Probe](Probe.lean), [PeriodSearch](PeriodSearch.lean) | Equality-only streaming matcher, two-piece intersection and minimum period |
| Appendices B–C | [BlockMax](BlockMax.lean), [Longest](Longest.lean), [LocalSearch](LocalSearch.lean) | Capped block maximum, longest repeated prefix and all four local-period cases |

The section 2 consecutive-cuts statement is used on **internal** cuts.
[`critical_window`](Factorization.lean) gives a critical cut strictly
between `l` and `l+p` whenever `p > 1` and `l+p ≤ n`. This matters because
the cut convention also admits 0 and `n`. For `ab` both end cuts have
local period 1 and only the middle cut is critical.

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

## Resource model

`Timed.work` counts normalized word-RAM work. Loop iterations, comparisons,
and bounded record operations carry constant charges. Some searches charge
their full allowed interval even on an early return. The unit assumes
constant-time input indexing, symbol equality and arithmetic on a fixed
number of words, including shifts, division and remainder. The scale count
is computed once. The evaluator reserves work for finding dyadic scales
even using successive shifts.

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
tags and temporary fields are separate. Input-dependent iterations are
tail calls. The remaining list traversal in `CandidateWork.collect` has
depth at most 56 for anchors and two for offsets.

These are source-level bounds with tail-call reuse and fixed nesting.
The proof does not model compiled instructions, object headers, garbage
collection or wall-clock performance. The three C++ checkers have their
own [scope and test limits](../README.md).

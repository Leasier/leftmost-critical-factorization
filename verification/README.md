# Verification programs

These programs are independent, definition-level checkers for the structural claims used by the manuscript. They are intentionally not presented as efficient implementations of the theoretical algorithm.

`threshold_audit.cpp` computes the global period, every local period, the leftmost critical cut, cyclic threshold distances, and the original pending/cache invariants by direct loops. It tests restricted-growth equality patterns, recursive-family words, random/perturbed-periodic words, and constructed AAB cases.

`threshold_constant_audit.cpp` includes `threshold_audit.cpp` with its main function disabled. It independently computes local periods and cyclic thresholds, constructs the local candidate lists by direct scans, and exercises the 30-bit pending/target representation. It also retains oracle arrays and event traces so that it can check exact decoding, threshold non-overtaking, near-doubling target hits, quantized residual bounds, and the final leftmost answer. Those vectors and direct scans are checker-only instrumentation and are not part of the constant-space algorithm.

The second checker uses a fixed-capacity array of packed 32-bit slots sufficient for its test suite. The theoretical space proof is the scale-by-scale 30-bit field argument in the paper; the fixed capacity in the checker should not be mistaken for a general input-size implementation.

Run both programs with a C++20 compiler:

```sh
g++ -std=c++20 -O2 threshold_audit.cpp -o threshold_audit
./threshold_audit
g++ -std=c++20 -O2 threshold_constant_audit.cpp -o threshold_constant_audit
./threshold_constant_audit
```

The output files in this directory are the stdout captured from the reruns used for this repository. Passing finite tests is evidence about the tested cases and implementation invariants; it does not replace the proofs in the paper.


## Quantization constants and test coverage

The `K` argument passed to `constant_check` is the quantization constant
`K0` in `b(a)=max(1,floor(a/K0))`. The recorded 847,005-input run uses:

- 820,987 restricted-growth equality patterns of lengths at most 11:
  `K0=16`;
- 18 recursive-family runs (nine words, each checked twice):
  `K0=16` and `K0=1024`;
- 6,000 random or perturbed-periodic words:
  `K0=16`;
- 20,000 constructed near-doubling AAB cases:
  `K0=8`.

Only the nine recursive-family runs at `K0=1024` use the theoretical
quantization constant. The `K0=8` and `K0=16` runs are deliberately
coarser stress tests intended to trigger more partial jumps; they check
safety, record reconstruction, and availability behavior, but do not
supply evidence for the `13/14` amortized recurrence at those constants.
The separate 845,994-input threshold checker does not exercise packed
quantized targets.

The constant-space checker includes a regression for the word
`aabbabbabaaa`, which has `p=10`, `k=2`, and local periods
`mu(6)=1`, `mu(7)=10`. It guards against incorrectly asserting
that the threshold cut must have local period exactly equal to the
source event's weight.

## Lean proof of the leftmost-cut characterization

[`lean/Leftmost.lean`](lean/Leftmost.lean) formalizes the leftmost-cut
characterization in the [preliminaries](../paper/main.tex) (`lem:leftmost`,
Kosolobov's Lemma 4). From the repository root, run

```sh
cd verification/lean
lean -DwarningAsError=true Leftmost.lean
```

The local `lean-toolchain` selects Lean 4.37.0 with elan. The file uses
only Lean's prelude. Its three `#print axioms` commands should each report
`[propext, Classical.choice, Quot.sound]`.

- `Leftmost.exists_early_critical` proves that some critical cut lies below
  the minimum period `p`. The proof uses two opposite maximal suffixes and
  an auxiliary ordering of the letters occurring in the word.
- `Leftmost.leftmost_characterization` proves `k < c_* < p` for `p > 1`,
  where `k` is the longest prefix repeated at a shift `0 < s < p`. Every cut
  strictly between `k` and `c_*` has an internal minimum local period.
  Thus `c_*` is the first cut after `k` with an external minimum local period.
- `Leftmost.leftmost` proves existence for every nonempty word over an
  arbitrary alphabet and includes the `p = 1` case, where `c_* = 0`.

This justifies the scan's starting position. Thresholds, packed records,
the C++ programs, and the algorithm's time and space bounds remain outside
the scope of this proof.

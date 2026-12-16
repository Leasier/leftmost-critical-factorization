# Verification programs

These programs are independent, definition-level checkers for the structural claims used by the manuscript. They are intentionally not presented as efficient implementations of the theoretical algorithm.

`threshold_audit.cpp` computes the global period, every local period, the leftmost critical cut, cyclic threshold distances, and the original pending/cache invariants by direct loops. It tests restricted-growth equality patterns, recursive-family words, random/perturbed-periodic words, and constructed AAB cases.

`threshold_constant_audit.cpp` includes `threshold_audit.cpp` with its main function disabled. It independently computes local periods and cyclic thresholds, constructs the local candidate lists by direct scans, and exercises the 30-bit pending/target representation. It also retains oracle arrays and event traces so that it can check exact decoding, threshold non-overtaking, near-doubling target hits, quantized residual bounds, and the final leftmost answer. Those vectors and direct scans are checker-only instrumentation and are not part of the constant-space algorithm.

The second checker uses a fixed-capacity array of packed 32-bit slots sufficient for its test suite. The theoretical space proof is the scale-by-scale 30-bit field argument in the paper; the fixed capacity in the checker should not be mistaken for a general input-size implementation.

`lemma_audit.cpp` shares no code with the two programs above. They follow one scan and check what that scan meets; this program checks each lemma in the generality in which the paper states it, at every cut (or pair of cuts) that satisfies the hypotheses. It covers the quoted lemmas of Kosolobov (unbordered halves, leftmost cut, gap, maximum crossing, square containment), the threshold and doubling lemmas, the `AAB` run lemma, near-doubling reuse, the candidate-list and short-window lemmas, the pairwise form of dyadic spacing, and the plain scan. It also runs the procedures of the appendices (two-stream enumeration, the period, `k` through BlockMax, and the four-case local-period query) with naive occurrence search and compares them with the definitions; the other checkers take these values from direct loops and never exercise those procedures. A failed check does not abort: every check reports its count and its shortest counterexample, and the exit status is nonzero if any failed.

Run all three programs with a C++20 compiler:

```sh
g++ -std=c++20 -O2 threshold_audit.cpp -o threshold_audit
./threshold_audit
g++ -std=c++20 -O2 threshold_constant_audit.cpp -o threshold_constant_audit
./threshold_constant_audit
g++ -std=c++20 -O2 lemma_audit.cpp -o lemma_audit
./lemma_audit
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

## Inputs of the lemma checker

The exhaustive suites of the two threshold checkers stop at length 11, where no near-doubling pair exists (their `near` counter is 0 there), so near-doubling is reached only through the recursive family and one constructed `AAB` shape. The lemma checker therefore adds structured words: random words, perturbed periodic words, towers of nested `AAB` templates, fixed points of random morphisms, and concatenated powers, most of them wrapped as `# T # T[0:L) #` so that the cuts before the leftmost critical cut cover `T`. The recorded run has 392,968 internal events before the critical cut, 7,998 near-doubling pairs, and 2,987 weight-`a` cuts after such pairs.

`./lemma_audit P B S` changes the pattern length, the binary length, and the number of structured words; the defaults are `10 16 60000` and take a few seconds. A run with `11 21 1500000` (4,416,096 words, 201,214 near-doubling pairs) also passed every check; its output is not recorded here.

The same limits apply as above: these are finite tests of the lemma statements. They do not test the amortized time bound, and no program in this directory implements the linear-time algorithm.

## Lean proofs

The [Lean sources](lean/) use Lean 4.37.0 and its prelude. With elan and
Python 3 installed, run the following from the repository root.

```sh
cd verification/lean
python3 check.py
```

The checker compiles the local imports of [`Audit.lean`](lean/Audit.lean) in
a fresh directory, treats warnings as errors, checks the axiom reports and
replays the declarations with `leanchecker`. Pass `--independent` to also
export the listed proof terms, replay the export, and verify it with Nanoda.
The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

### Lean proof of the leftmost-cut characterization

[`Leftmost.lean`](lean/Leftmost.lean) can also be checked on its own with
`lean -DwarningAsError=true Leftmost.lean` in `verification/lean`.

- `Leftmost.exists_early_critical` proves that some critical cut lies below
  the minimum period `p`. The proof uses two opposite maximal suffixes and
  an auxiliary ordering of the letters occurring in the word.
- `Leftmost.leftmost_characterization` proves `k < c_* < p` for `p > 1`,
  where `k` is the longest prefix repeated at a shift `0 < s < p`. Every cut
  strictly between `k` and `c_*` has an internal minimum local period.
  Thus `c_*` is the first cut after `k` with an external minimum local period.
- `Leftmost.leftmost` proves existence for every nonempty word over an
  arbitrary alphabet and includes the `p = 1` case, where `c_* = 0`.

### Structural results and amortization

| Manuscript | Lean modules | Result |
| --- | --- | --- |
| Section 2 | `Geometry` | Both one-sided unbordered halves, gap, maximum crossing, and containment |
| Section 3 | `Threshold`, `Terminal` | Extension stops, the first **positive** unbordered rotation exists, the threshold is independent of context, and the next weight at least doubles |
| Section 4 | `Template`, `NearDoubling` | Phase uniqueness, the `AAB` subclaim, and the exact endpoint, block, and common threshold for reuse |
| Section 5 | `Occurrences`, `Window`, `Candidates` | Short-window progression and a complete candidate list of at most 112 pairs |
| Section 8 | `Amortized` | Total event weight at most `64*p` for a trace satisfying the local spacing, doubling, and reuse conditions |

The structural proofs cover arbitrary input lengths. The amortization theorem
currently takes the trace conditions as hypotheses. These files do not yet
connect them to an execution of the packed scan or verify the C++ checkers.

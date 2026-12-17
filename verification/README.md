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

These finite C++ tests cover the lemma statements. The proof of the
amortized bound for the executable scan is in the Lean development below.

## Lean proofs

[`Leftmost.word_ram_result`](lean/RAMFinal.lean) proves that one fixed
program finds the least global period and the **least** critical cut of
every nonempty read-only word, using only equality tests on pairs of
input positions. The machine runs in linear time and uses a constant
number of extra words. See the [machine model](lean/Machine.md) for the
instruction set, bit widths and resource accounting.

[`Leftmost.main_result`](lean/Main.lean) gives the corresponding source
result, including a normalized work bound and the live data of each
routine. See the [proof map](lean/README.md) for the mathematical results.

The sources use the prelude of Lean 4.37.0. With Python 3 and the pinned
toolchain on `PATH` (or selected by elan), run from the repository root.

```sh
cd verification/lean
python3 check.py --independent --stress
```

The [verify workflow](../.github/workflows/verify.yml) runs this command on
pushes and pull requests in a separate job from the C++ checkers. When
updating [lean-toolchain](lean/lean-toolchain), also update the SHA-256 of
the Linux release archive in the workflow.

- `python3 check.py` compiles all modules in a fresh temporary directory
  with warnings treated as errors, checks the axiom reports for the
  declarations in [`Audit.lean`](lean/Audit.lean), and replays each module with
  `leanchecker`.
- `--independent` also exports the audited proof terms with `leanexport`,
  replays that export with `leanchecker` and checks it with `nanoda_bin`.
  The allowlist contains only `propext`, `Classical.choice` and `Quot.sound`.
- `--stress` runs [`Regression.lean`](lean/Regression.lean) against the
  definitions on 8,190 binary and 9,840 ternary words. It checks both
  local-period routines at all 181,956 cuts and two partial jumps at
  `K0 = 1024` on words of lengths 8,199 and 8,205. The latter illustrates
  [which quantum bounds the residual](lean/Boundaries.md#quantized-jumps).
  [`RAMRegression.lean`](lean/RAMRegression.lean) runs the compiled solver
  on a stack machine and on the finite-word register machine. It also
  checks 57,330 arithmetic and symbol-comparison cases.

The theorem counts word-RAM instructions with constant-time word arithmetic
and symbol comparison. It makes no claims about elapsed time or heap
allocation in Lean or the C++ checkers.

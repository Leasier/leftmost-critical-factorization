# Leftmost Critical Factorization over an Unordered Alphabet

This repository contains a standalone research manuscript and definition-level checkers for a deterministic linear-time, constant-extra-word construction for finding the leftmost critical cut of a read-only word over an arbitrary unordered alphabet.

## Contents

- `paper/main.tex` — complete English LaTeX source, including the bibliography.
- `paper/main.pdf` — compiled manuscript.
- `paper/build.sh` — reproducible PDF build using `pdflatex`.
- `verification/threshold_audit.cpp` — checker for the threshold-certificate scan.
- `verification/threshold_constant_audit.cpp` — checker for the locally encoded pending/target records and quantized jumps. It includes `threshold_audit.cpp` with its test driver disabled.
- `verification/lemma_audit.cpp` — independent statement-level checker: each lemma is tested at every cut that satisfies its hypotheses, not only along one scan. It also runs the appendix procedures for `p`, `k`, and local periods against the definitions.
- `verification/*-results.txt` — output from the actual reruns recorded for this repository.
- [`verification/lean/`](verification/lean/) — an executable Lean 4 solver and a [finite-word machine proof](verification/lean/RAMFinal.lean) of the least critical cut, linear time and constant extra words. See the [proof map](verification/lean/README.md) and [verification instructions](verification/README.md#lean-proofs).
- `verification/README.md` — scope and limitations of the checkers.

## Build the paper

From the repository root:

```sh
cd paper
./build.sh
```

The build requires a TeX Live installation with `pdflatex` and the following packages: `geometry`, `fontenc` (T1), `lmodern`, `microtype`, `amsmath`, `amssymb`, `amsthm`, `mathtools`, `booktabs`, `enumitem`, `algorithm`, `float`, `algpseudocode` (from `algorithmicx`), `tikz` (with the `arrows.meta`, `positioning`, `calc`, and `patterns` libraries), `hyperref`, `cleveref`, `natbib`, and `url`. The bibliography is embedded in `main.tex`, so BibTeX is not required.

## Run the checkers

From the repository root:

```sh
cd verification
g++ -std=c++20 -O2 threshold_audit.cpp -o threshold_audit
./threshold_audit

g++ -std=c++20 -O2 threshold_constant_audit.cpp -o threshold_constant_audit
./threshold_constant_audit

g++ -std=c++20 -O2 lemma_audit.cpp -o lemma_audit
./lemma_audit
```

The recorded runs cover 845,994 inputs for the threshold checker and 847,005 inputs for the constant-space metadata checker. In the 847,005-input run, restricted-growth patterns (820,987) and random/perturbed-periodic words (6,000) use quantization constant `K0=16`; the nine recursive-family words are each checked with both `K0=16` and the theoretical `K0=1024` (18 runs); and the 20,000 constructed near-doubling AAB cases use `K0=8`. The coarser constants deliberately trigger more partial jumps and test correctness/representation, not the theoretical amortized bound for `K0=1024`. The 845,994-input threshold checker does not use the packed quantized-target mechanism.

The recorded run of the lemma checker covers 266,934 words (all equality patterns of length at most 10, all binary words of length at most 16, the recursive family, and 60,000 structured words) and 270,696 `AAB` templates. See `verification/README.md` for what it does and does not check.

## Important scope note

The C++ programs are **checkers, not implementations of the asymptotically optimal algorithm**. They use slow direct oracles for global periods, local periods, cyclic threshold distances, and candidate enumeration. The second checker does exercise packed pending/target fields and checks reconstruction, non-overtaking, target soundness, and final answers. Its auxiliary vectors and direct oracles are test instrumentation. The `O(n)` time and `O(1)` extra-word bounds are established by the mathematical construction and cited matching primitive in the manuscript, not by the runtime of these checkers.

The [Lean development](verification/lean/) includes its own equality-only streaming matcher. It compiles the algorithm to a [word RAM](verification/lean/Machine.md) with a fixed read-only program. The proof counts instructions through halt and bounds all writable storage at every step. The C++ programs, Lean compiler and runtime are outside the formalization.

The manuscript is a research manuscript and has not undergone independent peer review. No claim of literature priority is made.

## AI Attribution

This work, including the algorithm design, mathematical proofs, and manuscript preparation, was carried out using GPT models, primarily GPT 6.2 Astra Xhigh and GPT 6.2 Sol Max.

# Boundary cases in the manuscript

These notes refer to the [December source](../../paper/main.tex). The
proofs use the following formulations. The only case that distinguishes
two different quantization scales is the [last one](#quantized-jumps).

## Internal cuts

In [Section 2](../../paper/main.tex#L88), take the `p-1` consecutive
cuts strictly inside a length-`p` window. If `p > 1` and `l+p ≤ n`,
[`critical_window`](Factorization.lean) gives a critical cut `c` with
`l < c < l+p`. Including an end cut would fail on `ab`, whose local
periods are `[1, 2, 1]`. The use on the second copy in `FF` satisfies
the internal-cut condition.

## Ordinary extension and doubling

The [remark after the threshold example](../../paper/main.tex#L257)
needs two ranges for an event of weight `d`, ordinary endpoint `H`
and next position `q`.

- In `[i,H]`, `μ(j) ≤ d` by [`Advance.skip`](Transition.lean). For
  `00101000` the scan advances from 3 to 5, with `H = 4` and
  `μ(3) = μ(4) = 2`. See [`ordinary_skip`](Examples.lean).
- In `(H,q)`, `μ(j) < d` by [`Problem.jump_residual`](Provenance.lean).
  Together these bounds give the non-overtaking argument of Section 7.

At the threshold `N` the bound can be strengthened to `2*d < μ(N)`,
including when the right half would be truncated. If `2*d` were
feasible, comparing at `H-d` would give `w[H-d] = w[H+d]`. The run
gives `w[H-d] = w[H]`, contradicting the mismatch at `H`. See
[`Threshold.strict_double`](Threshold.lean).

For the [near-doubling test](../../paper/main.tex#L554), the accepted
weights satisfy `3*D < 7*a` and `2*a ≤ D`. Thus the interval is
`(3D/7,D/2]` and its endpoint ratio is `7/6`. Two accepted weights
have ratio strictly below `7/6`, so at most one pending source qualifies.

## Block maximum

In [Appendix B](../../paper/main.tex#L715) an interval of width `L`
can contain **up to** `L` progression starts. On `aaaab` the first
block doubles the scale to `L = 2` and both starts in `[1,3)` match
`aa`. The exceptional equality `A = E-x < H` means that the two
templates end at the same relative offset. On `aaabaaaab` the prefix
breaks at `A = 3`, the other copy breaks at `E = 8` and the match at
`x = 5` continues through that offset. See [`full_block` and
`equal_offsets`](PrimitiveExamples.lean). The work remains linear in `L`.

## Quantized jumps

In [Section 7](../../paper/main.tex#L556), the residual is controlled by
the weight of the event that actually jumps. Let `b(d) = max(1,⌊d/1024⌋)`.

- If a weight-`a` event is reached and hits its target,
  [`Problem.short_tail`](Trace.lean) gives a residual below `b(a)`.
- If a jump at weight `D` passes the proposed target endpoint `G`
  of a smaller event, [`Problem.jump_residual`](Provenance.lean)
  gives a residual below `b(D)`. The skipped event contributes zero
  to the actual event sequence in Section 8.

The [second long regression](Regression.lean) separates these bounds.
Take `A = 0^1023 1`, `B = A A 1`, `C = B B 1` and `w = 1111 C C 111`.
The word has length 8,205, least period 8,201 and leftmost critical
cut 8,199.

| Cut | Local period | Ordinary endpoint | Threshold |
| --- | ---: | ---: | ---: |
| 5,126 (source) | 1,024 | 5,127 | 6,150 |
| 6,150 (jump) | 2,049 | 6,152 | 8,199 |
| 7,175 (skipped) | 1,024 | 7,176 | 8,199 |

The jump of 2,046 positions from endpoint 6,152 reaches 8,198 and
passes `G = 7,176`. The residual is 1. It is strictly below `b(2049) = 2`
and equals `b(1024) = 1`. The regression checks the scan prefix, the
source lookup, the two thresholds, the skipped event and the answer.
Run `python3 check.py --stress` from this directory to reproduce it.

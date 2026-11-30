# Independent review of the binary-label assessment

**PASS for the frozen author packet and the stated conditional conclusions.**
If either specified 29-apex inventory were realized as the complete radius
fibers of a GP37 configuration, the binary span of all even-cycle supports
would have rank between 32 and 34. Its even-weight perpendicular code is
supported on the eight exceptional apices, has dimension between two and
four, and has minimum distance at least four. The four listed two-bit color
patterns are exact.

The endpoint argument survives both groupings of the eighteen two-edge
paths. This strengthening was identified during the independent review and
incorporated before the author froze the packet. The final frozen version
does not claim that the eighteen-fiber regrouping escapes the code constraint.

The code conditions themselves are consistent. The exhibited binary space
does not construct a complete labeled fan partition or a geometric
configuration. Neither inventory is excluded in full, and H3 remains open.

## Inputs and independent method

The author note, checker, certificate, manifest, and prior parity proof and
review are bound by exact hashes in
`INDEPENDENT_BINARY_LABEL_REVIEW.json`. The author note is
`BINARY_LABEL_ASSESSMENT.md`, SHA256
`ef09913a6796d741d9402b904268c2937c388d0f7e16157789c00cec0a724485`.
All author and earlier packet bytes are preserved, including their
historical status statements.

The adjacent `independent_binary_label_review.py` imports no author module
and does not execute an author checker. It uses tuple-vector row reduction,
enumerates actual two-dimensional length-eight codes, reconstructs fan
counts from vertex-edge incidence matrices, and checks the normalized
endpoint-collision calculation. It computes graph slack from the original
ordered-two-step minus open-middle plus isolate definition, rather than
assuming the author's equivalent expression. The universal conclusions
rest on the arguments reviewed below; these bounded calculations accompany
them.

## The linear-algebra and labeling bridge

The frozen parity proof assigns an integer alternating affine relation to
every even fan cycle. Its reduction modulo two is precisely the cycle's
support. For the matrix of all such integer relations, real rank is at most
34: the constant vector and the two coordinate vectors lie in its kernel
and are independent under noncollinearity. An invertible binary minor has
odd integer determinant, so the binary rank is no larger. Thus the span
`W` of all even-cycle supports has dimension `r <= 34`.

Every support is even, so the constant vector `1` belongs to `W`'s
perpendicular space. Two further vectors independent modulo `1` give an
affine-spanning two-bit labeling with zero XOR on every even cycle.
Conversely, such a labeling gives three independent perpendicular vectors
and hence the same rank bound. The labeling alone adds no stronger bound.

At an all-even saturated apex `a`, summing component supports puts
`1 + e_a` in `W`. A perpendicular vector `h` therefore satisfies

\[
h_a=\sum_{p\in X}h_p\quad\text{in }\mathbb F_2.
\]

The constant vector has odd weight 37. The even-weight subspace of the
perpendicular space consequently has codimension one and dimension

\[
\dim H=(37-r)-1=36-r\ge2.
\]

Every member of `H` vanishes at the 29 specified saturated apices. It is
therefore an even code on the remaining eight coordinates. This is a
conditional consequence of a hypothetical simultaneous realization of the
inventory, not a construction of such a code from unlabeled scalar data.

## Why regrouping does not permit a word of weight two

For the first inventory there is a short argument. A word supported on
`{u,v}` makes every even cycle at apex `u` omit `v`. All cycles in the
inventory are even. The four fibers containing paths could then supply at
most eight incident edges at `v`, although its degree in the complete
completion graph is 35.

The stronger graph argument uses only a genuine edge partition of `K36`
into cycles and exactly eighteen paths, each of two edges. At each vertex,
cycles and occurrences as a path middle contribute even degree. Its path
endpoint multiplicity is therefore odd. The eighteen paths have only 36
endpoint occurrences in total, so each of the 36 vertices occurs as an
endpoint exactly once.

Suppose `v` belongs to no cycle component. Its one endpoint occurrence and
its occurrences as a path middle must account for degree 35. Thus `v` is
the middle of seventeen paths and is an endpoint of the remaining path.
The 34 endpoints of the seventeen paths are all distinct. They are exactly
the vertices other than `v` and its endpoint partner `u` in the remaining
path. That last path has form `v-z-u`, with `z` different from `u,v`.
Hence `z` is already an endpoint in one of the paths centered at `v`.
The edge `vz` is used twice, contradicting the edge partition.

Every vertex must therefore belong to a cycle component. This elementary
graph lemma does not itself require the cycles to be even. Both inventories
have only even cycles, so it contradicts the exclusion from cycles forced
by any weight-two word of `H`. Both groupings consequently have minimum
distance at least four.

The finite replay normalizes `v=0`, `u=1`, and the other endpoint pairs to
`(2,3),...,(34,35)`. Any pairing can be brought to this form by relabeling.
All 34 possible middle vertices of the last path independently yield a
duplicate edge. This checks the local calculation; it is not a search for
global fan partitions.

The exact path-length hypothesis matters. The two simple paths
`0-1-2-3` and `2-0-3-1` partition all six edges of `K4`; every vertex is an
endpoint once, but the specified decomposition has no cycle component.
The checker verifies this boundary example. The endpoint argument is not
claimed for arbitrary longer paths.

## Code dimension, color patterns, and the ambient example

All nonzero words in `H` are even and have weight at least four. The same
holds for differences of distinct codewords. Hamming balls of radius one
are consequently disjoint, each with nine elements in a space of size 256.
Thus `9 * 2^dim(H) <= 256`. Dimension five would require 288 elements, so
`dim(H) <= 4`. Combining this with `dim(H)=36-r` gives `32 <= r <= 34`.

The 29 full-fan rows are independent. In these specific inventories every
dense fan is a single `C36`, so its support is the corresponding full-fan
row; the second dense radius at an apex supplies the same binary support.
At least three further independent rows must therefore come from cycles
in thin fibers. This wording would need reconsideration for a different
inventory in which saturated fans had multiple component cycles.

For two independent words, let the three nonzero label multiplicities be
`a,b,c`. The nonzero words of their span have weights `a+c`, `b+c`, and
`a+b`. These weights are even and at least four, and `a+b+c <= 8`.
The independent enumeration considers all 99 eligible nonzero even
length-eight words and all pairs whose sum is also eligible. Deduplicating
by each code's three nonzero words gives exactly 1,225 two-dimensional
codes:

| Nonzero color multiplicities, up to permutation | Number of codes on eight labeled coordinates |
|---|---:|
| `(0,4,4)` | 35 |
| `(1,3,3)` | 560 |
| `(2,2,2)` | 420 |
| `(2,2,4)` | 210 |

Their ten ordered multiplicity patterns agree exactly with the author
certificate. In particular their nonzero labels occupy at least six of
the eight exceptional coordinates. This enumeration is bounded to
two-dimensional codes; the dimension bound for all `H` is the preceding
analytic Hamming-ball argument.

The proposed example partitions the eight exceptions into two sets of
four, with indicator vectors `h1,h2`. Their span has nonzero weights
`4,4,8`. The three constraints `1,h1,h2` are independent. Their
perpendicular space has dimension 34 and contains all 29 full-fan rows.
The checker additionally constructs an explicit basis: pair vectors
within the 29-element zero-color class and within each four-element
nonzero-color class. Its rank is `28+3+3=34`. The resulting color counts
are exactly `29,4,4,0`.

This certifies consistency of the derived binary conditions. It does not
show that these basis vectors are individual cycle supports, that the
required cycles generate this space, that all fan edges are used exactly
once, or that integer affine relations with appropriate signs have a GP37
realization.

## The scalar regrouping checks

The independent graph calculation confirms both profiles for `k=0,1,2`:

| Per-apex quantity | Value |
|---|---:|
| Edge mass | 630 |
| Degree-two fan-vertex mass | 612 |
| Ordered adjacency mass | 1224 |
| Ordered two-step mass | 1188 |
| Degree-one line-graph vertices | 36 |
| Graph slack `Phi` | 594 |
| Ordered radius energy | `6894 + 864k` |
| Clean-pair capacity | `2241 + 432k` |
| Triangle and double-common flags | 0 |

The initial grouping has four path-containing fibers; the replacement
has eighteen copies of `C10` plus one disjoint two-edge path, together
with `34-3k` copies of `C12`, one `C6`, and `k` copies of `C36`.
The counts coincide exactly, and the relevant fields also match the
prior frozen parity certificate. Equality of scalar data does not supply
the edge partitions required by the endpoint proof.

## Replay and final scope

From any working directory, run:

```sh
python3 /path/to/erdos-work/binary-labels/independent_binary_label_review.py
```

Only the Python standard library and the adjacent frozen packets are
required. The default mode compares a deterministic receipt without
writing; `--emit` writes only this reviewer's receipt. No author file is
executed or changed.

The reviewed result is an ordinary conditional rank and code constraint.
The endpoint lemma adds a valid constraint beyond the first four-fiber
argument, but the feasible ambient code remains a concrete boundary to
what has been proved. There is no large SAT search, simultaneous coloring,
Euclidean realization, new Lean proof, or official catalogue acceptance
in this review.

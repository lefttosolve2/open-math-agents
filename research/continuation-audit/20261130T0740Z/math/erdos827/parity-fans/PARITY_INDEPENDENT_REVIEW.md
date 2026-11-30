# Independent review of the saturated-fan parity constraint

**PASS for the exact author files bound in the adjacent receipt.** The ordinary proof establishes at most 34 distinct apices with an all-even saturated fan in a 37-point planar set with no three collinear and no four concyclic. If 34 such apices exist, every even cycle of every radius fan meets the three exceptional points in either zero or three points. At most 33 apices can admit a saturated fan consisting only of four-cycles.

The bounds concern distinct apices. They neither bound the number of radii at an apex nor require every saturated fan to have even cycles. The result supplies a new cross-apex obstruction to the particular earlier 37-apex C36 inventories. It does not prove the registered H3 or the full GP37 theorem, and it does not contradict the earlier numerical feasibility certificates.

## 1. Inputs and independent method

The reviewed author note is [SATURATED_FAN_PARITY_CONSTRAINT.md](SATURATED_FAN_PARITY_CONSTRAINT.md), SHA-256 `08015994e805251bb4b132b6e0231b2f47f27612dab4972635d4ce92969be7c6`. The author script, certificate, manifest, four stated source snapshots, prior scalar certificates and independent receipts, and the exact source graph-slack definition are hash-bound in [PARITY_INDEPENDENT_REVIEW.json](PARITY_INDEPENDENT_REVIEW.json).

I read the proof separately and reconstructed the finite checks in [independent_parity_review.py](independent_parity_review.py), without importing or executing the author's script. The independent checker uses list-based row reduction over F2, fraction-free integer determinants, an incidence-matrix construction of each line graph, and direct counts of unordered clean pairs. This differs from the author's bitmask rank calculation and set-intersection graph implementation. The universal geometric and linear-algebra conclusions rest on the proof reviewed below; finite examples do not substitute for those arguments.

Two wording issues were corrected before the final author freeze: the parallelogram was written consistently as `Q = B union {q}`, and the odd-cardinality generalization explicitly retained the same general-position hypotheses. No author file was changed by the reviewer.

## 2. Geometric relation and rank obstruction

For a fixed chord consisting of the apex a and a neighbor v, a prescribed positive circumradius gives at most two possible centers: they are intersections of the perpendicular bisector of the chord with the circle of that radius around a. Each circle contains at most one additional point of X, since four concyclic points are excluded. Thus the fan has degree at most two. All circumcenters are defined because no three points are collinear.

Adjacent fan edges at v give two distinct centers. Equality of the centers would put the apex, v and the two distinct neighbors on the same circle. In coordinates with a=0, their common projection on the chord is v/2, and their perpendicular components are opposites. Therefore their sum is v, or a+v in untranslated coordinates. The tangent case has only one center and cannot occur for these two edges.

On an even cycle, alternating the adjacent-center equations cancels each center exactly once with each sign. The apex coefficient also vanishes. This produces the integer affine relation with coefficients alternating +1 and -1 on the cycle and zero elsewhere. The checker verifies the coefficient cancellations for every possible even cycle length from 4 through 36; the same cancellation is valid at arbitrary even length.

A 36-edge fan on 36 vertices of maximum degree two has degree exactly two at every vertex, so it is a disjoint union of simple cycles. If all cycles are even, sum one alternating relation for each component. The resulting row has zero at its apex and odd coefficients, namely +1 or -1, at every other point. Its coefficient sum and both coordinate-weighted sums vanish.

Modulo two, the row is the all-ones vector plus the apex coordinate vector. For any nonempty proper subset S of rows, their sum is the indicator of S when |S| is even, and the indicator of its nonempty complement when |S| is odd. Consequently any 35 distinct rows are independent over F2. An odd integer minor is nonzero over the reals, so those actual integer rows would have real rank at least 35.

Their real kernel contains the constant coordinate vector and the x and y coordinate vectors. These three vectors are independent because X is not contained in a line. The real rank is therefore at most 34, giving the contradiction. The argument does not use an all-five-subsets-bad premise.

The replay obtains the expected ranks 0,1,...,36,36 for the canonical prefixes of 0 through 37 apex rows. It also independently computes an odd 35-by-35 canonical minor of determinant 1 in absolute value. This minor is an explicit check of the mod-two witness, not a claim that the unknown signed geometric matrix has the same integer determinant.

## 3. Equality at 34 apices

Let A be 34 such apices and B the remaining triple. The 34-by-34 apex-column block reduces to I+J over F2. Since 34 is even, J squared is zero and I+J is its own inverse in F2. Its actual integer determinant is therefore odd. The checker computes determinant -33 for the canonical zero/one block and verifies its square is the identity modulo two.

The actual 34 affine-relation rows span the full real relation space: that space has dimension 34 and these rows are independent. For any even-cycle relation z, its expansion coefficients in that basis are determined by the apex coordinates as `z_A M_A^{-1}`. This expression is rational with odd denominators, even though the point coordinates themselves need not be rational. Reduction modulo two is therefore legitimate. No reduction of arbitrary real numbers is used.

All entries of every basis row in each exceptional column are odd. Hence the three exceptional coefficients of z have the same parity. The coefficients of an even-cycle relation are odd exactly on the cycle's vertices. Its support must consequently contain all three exceptional points or none. This applies to any even cycle, at any radius and any apex, including a fan whose apex itself lies in B. In that last case the cycle omits the apex and must omit the other two exceptional points as well.

The independent nullspace calculation produces three basis vectors: each is one on all A columns and on exactly one B column. Their orthogonality constraints reproduce all 16 possible combinations of the A-support parity and the three B-support bits. Only the two patterns with all three B bits equal to the A parity belong to the rowspace. The odd-denominator argument is the necessary bridge from the real relation space to that finite calculation.

## 4. Why four-cycle saturation improves the bound

A four-cycle relation says opposite vertex sums are equal, so its vertices form a parallelogram. It is nondegenerate under the no-three-collinear hypothesis. Given three noncollinear points u,v,w, the only possible fourth vertices are `u+v-w`, `u+w-v`, and `v+w-u`. Two distinct candidates have midpoint equal to one of u,v,w. A set with no three collinear can contain at most one candidate. The checker verifies these three midpoint identities as exact formal coefficient equalities.

Suppose 34 apices each had an all-C4 saturated fan. The exceptional-triple result forces every such fan to have a C4 component containing B. The unique allowable completion q is the same for every fan, belongs to A, and is different from all points of B. But the fan at apex q would need the component `B union {q}`, which contains its own apex and is therefore forbidden. This contradiction proves the bound 33. Neither bound is claimed to be attained or sharp.

## 5. Conditional endpoint consequences

The source [K58_ENDPOINT.md](../dense-next/independent-sources/K58_ENDPOINT.md), pinned to repository commit `4a70269a65ca7e854b93d099f917d0bc956a30c7`, already derives at least 42 saturated apex-radius pairs under its retained endpoint hypotheses. The present parity argument does not re-prove those hypotheses or assert the endpoint unconditionally.

If those saturated fans are all even, at most 34 apices support them, leaving at least 42-34=8 radii beyond one per supporting apex. If all are unions of C4 components, the corresponding excess is at least 42-33=9. Several excess radii may occur at one apex. More generally, among m saturated apices, at least max(m-34,0) admit no all-even saturated fan; each saturated fan there has at least two odd components, since its total of 36 vertices is even.

These are restrictions on the fan incidence pattern. They do not by themselves strengthen the existing scalar inequalities to a contradiction.

## 6. Two explicit limits of the obstruction

The frozen original scalar packet assigns k=1 to sixteen apices and k=2 to twenty-one, with k copies of C36 at that apex. The next-link packet preserves this fan inventory while changing the relevant scalar shadow data. Both particular inventories place an all-even saturated fan at every one of the 37 apices, so neither can be realized simultaneously as the radius fans of a GP37 configuration.

The scalar totals do not force that support pattern. Extending the same abstract profile to k=0 gives the following independently reconstructed values:

| Quantity at an apex | k=0 | k=1 | k=2 |
|---|---:|---:|---:|
| Fan edge mass | 630 | 630 | 630 |
| Degree-two fan-vertex mass | 612 | 612 | 612 |
| Phi | 594 | 594 | 594 |
| Ordered radius energy | 6894 | 7758 | 8622 |
| Clean-pair capacity | 2241 | 2673 | 3105 |

Eight k=0 apices and twenty-nine k=2 apices preserve K=58, energy 305190, Phi=21978, degree-two mass 22644 and every other listed affine global count. All 58 saturated radii then occur at only 29 apices, below the new support bound. The exact total clean-pair capacity is 107973. Allocations `1924, seven copies of 2241, twenty-nine copies of 3105` and `2016, seven copies of 2241, twenty-nine copies of 3105` give 107656 and 107748, respectively, with unused capacities 317 and 225. Every individual allocation is within its corresponding new profile capacity.

This validates only the redistribution of numerical counts and capacities. The many thin even cycles still impose affine relations; no proof is given that all such relations can hold in one configuration. The statement that the *apex-support bound alone* leaves this alternative is accurate and does not certify full parity compatibility.

There is also a separate parity-changing replacement: C36 and the disjoint union C5+C31 have identical values of every compared local scalar count. The independent graph reconstruction gives 36 edges, 36 degree-two vertices, ordered energy 1260, ordered adjacency mass 72, ordered two-step mass 72, Phi=36, no triangle or double-common flags, and clean-pair capacity 558 for each. The latter graph has two odd components. These values use the original source normalization `Phi = ordered two-step count - open-middle count + isolated count`, independently checked against the source partition identity. The comparison does not build compatible edge partitions, a global triangle coloring, actual pair links, or a Euclidean realization.

The original numerical feasibility statement, the later link-wedge exclusion of its first point, and this parity exclusion of the specified fan inventories are thus consistent. They constrain successively richer data without claiming that every numerical alternative has been eliminated.

## 7. Replay and status

From any working directory, run:

```sh
python3 /path/to/math/erdos827/parity-fans/independent_parity_review.py
```

Only Python's standard library is required. Preserve the sibling `dense-next/` and `endpoint-relaxation/` source layout. The default mode reads all inputs, recomputes the independent finite checks, and compares the deterministic receipt. `--emit` creates only this reviewer's receipt. It neither imports author code nor writes author files. The previous full numerical reviews are hash-bound and their relevant fan fields cross-checked, without repeating their unrelated 95- and 77-relation evaluations.

The registered H3, the unrestricted saturated endpoint and the GP37 theorem remain open in this work. No Lean elaboration or official checker acceptance is claimed for the new parity result.

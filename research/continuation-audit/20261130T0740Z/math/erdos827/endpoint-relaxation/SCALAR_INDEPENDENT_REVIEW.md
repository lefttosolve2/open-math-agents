# Independent review of the zero-mark scalar relaxation

**Result: PASS for the explicitly enumerated numerical system.** The final author note has SHA256 `583cb4235c5ee4aab54ced8d0ae9e5fa662562a5e42a7d398800ae6b2c215a8e`. Its 95 certificate rows, two aggregate apex profiles, and five individual abstract fan shapes agree with a separate exact computation. This review does not prove the retained Erdős 827 H3, construct a GP37 point set, or realize a common coloring of all triples.

The mathematical conclusion is precise: the stated finite collection of necessary scalar conditions has a feasible integer point. A sound argument using only that collection cannot establish its inconsistency. Additional link, coloring, or geometric compatibility conditions can exclude this point. Nothing here claims feasibility after adjoining such conditions.

## 1. Independence and source identity

The adjacent `independent_endpoint_review.py` reads the frozen JSON as data. It neither imports nor executes `verify_zero_mark_relaxation.py`. It constructs incidence matrices for the five edge lists, obtains their line graphs from the matrix products, reconstructs connected components, enumerates common neighbors and clean pairs, and evaluates every scalar row with integers or exact fractions. Python's standard library is sufficient.

All twelve source snapshots in the author's `SOURCE_MANIFEST.json` have been copied byte for byte to `review-inputs/`. The portable `REVIEW_SOURCE_BINDINGS.json` retains their original paths, pinned repository refs, SHA256 values, and Git blob identities. The checker verifies those bindings, including the original source manifest. This permits replay without the author's workspace layout.

The source formulas were also read and compared manually. The original H3 is the reduction at Git blob `1248d1e17e49d400e3e317b370a8e9fcf9a16a66`. The exact graph definitions and identities are in the preserved H2 proof source with SHA256 `94847a3396857c8dd25836ae58933955716cc44aea6869284f3af98cf81c837b`. This is a review of those source bytes and ordinary mathematics, not a new Lean elaboration or official checker receipt. Precise immutable repository URLs are in the source binding file.

## 2. The exact graph slack

In the source graph, vertices are triangles through the fixed apex; two are adjacent when they have the same radius and share a chord. Within a single fan, this is the line graph of that fan. The original definition is

\[
\Phi=\#\{\text{ordered nonadjacent two-step pairs}\}
      -\#\{\text{open middle vertices}\}
      +\#\{\text{isolated vertices}\}.
\]

The subtraction is natural-number subtraction in Lean. The replay checks that the two-step count is at least the middle count before evaluating it. It then separately checks both source identities, rather than defining the slack through one of those identities.

| Individual fan | Line-graph two-step pairs | Open middles | Isolated line vertices | Phi |
|---|---:|---:|---:|---:|
| C36 | 72 | 36 | 0 | 36 |
| C12 | 24 | 12 | 0 | 12 |
| Six disjoint two-edge paths | 0 | 0 | 0 | 0 |
| C6 plus three two-edge paths | 12 | 6 | 0 | 6 |
| Three two-edge paths | 0 | 0 | 0 | 0 |

The component reconstruction confirms that there are no C3 or C4 components. Every shape is a simple graph on at most 36 completion vertices and has maximum degree two. This verifies individual abstract shapes; it does not establish a Euclidean realization of them.

At either type of apex, the independent sums give 630 triangle slots, 1224 ordered adjacency incidences, 1188 ordered two-step pairs, 36 degree-one triangle vertices, no triangle flags, no double-common flags, and **Phi = 594**. Consequently,

\[
594+36=630,\qquad1224+594=630+1188.
\]

The 18 two-edge path components at every apex supply the degree-one term. Replacing this inventory with cycles and matchings would change Phi and would not verify the proposed point.

For the packing slack, I also used the original loss formula directly: thin loss is \(\sum m(12-m)=36\), dense loss is \(\sum(36-m)(m+24)=0\), and hence \(F_a=36+0-36=0\). All dense fibers have exactly 36 edges.

## 3. Aggregate and moment checks

Sixteen copies of the first apex profile and twenty-one of the second give

\[
K=58,\quad E_1=305190,\quad A=22644,\quad\Phi=21978,
\]

with total fan edge count 23310. The profiles have energies 7758 and 8622 and clean-pair capacities 2673 and 3105. The direct clean-pair enumeration requires a pair of distinct fan edges to be nonadjacent and to have no common line-graph neighbor. Its total is 107973. Allocating 2356 witnesses at one first-profile apex, 2673 at the other fifteen, and 3105 at each of the remaining twenty-one gives 107656. This is a scalar allocation of capacity, not a construction of five-subsets or a witness map.

The independent exact shadow computations are:

| Quantity | Value |
|---|---:|
| Number of triples | 7770 |
| Sum of extension degrees | 45288 = 4d |
| Number of five-sets in the formal histogram | 435897 |
| Five-face containment mass | 373626 = 33d |
| Both sides of the pair-shadow identity | 109890 |
| U, V, H | 0, 7145, 1429 |
| g, T | 1332, 12105 |

The extension degrees are five or six, so all the high-degree positive-part terms in the selected K57 and K58 formulas vanish. Both unreduced K58 clique-block upper bounds equal the chosen block order 7595. The unreduced link cover has slack 386. The original H3 excess, hull, weighted-link, and fan inequalities also hold.

The retained vertex budget has slack 634. The separate apex inequalities have slacks 634 at the first apex and zero at the other 36. This agrees with twice the unused clean-pair capacity, \(2(107973-107656)=634\). It is the slack at this one point, not a universal necessary amount of improvement.

All 95 labeled rows match the author certificate in left side, relation, right side, and inequality slack. These include the packing identity, exact collision identities, shadow moments, K57 and K58 link bounds, conic bounds, endpoint inequality, marked caps, collision coverage, and 37 individual apex capacities. Nonnegativity, parity of the deficit, and \(B=4C\) are separately checked.

## 4. Scope and the wording correction

All triangle-component and four-cycle marks vanish. Thus an improvement such as \(P\le cW\) with \(c\ge0\) still holds at the point. More generally, a new upper cap with nonnegative right-hand side there cannot remove a zero left-hand side.

The original draft's broader phrasing needed that qualification: a new upper inequality with negative right-hand side at the point could exclude it by encoding extra compatibility. The author amended the final frozen note explicitly, and this review binds only the amended bytes.

The following remain unconstructed and unproved:

- A family of bad four-subsets realizing the two histograms.
- Actual pair-link graphs realizing the aggregate block counts.
- Relabelings making all radius fibers partition the pairs at each apex.
- Agreement of the three apex views of each triple under one global radius coloring.
- A GP37 point set with the asserted equalities, or even geometric realizations of the five isolated graph shapes.
- The registered H3 conclusion, the parent five-point theorem, or impossibility for all values of K.

The formal hull count three satisfies the selected scalar hull inequality. It is not a hull construction. Twenty-one formal apices have two dense fibers, but the radii and triples are not assigned consistently across apices. The proof's useful content is the exact insufficiency of this listed relaxation; omitted structure remains a valid direction for further work.

## 5. Reproduction

Keep this directory, its frozen author files, and the twelve files in `review-inputs/` together. From any working directory run:

```sh
python /path/to/endpoint-relaxation/independent_endpoint_review.py
```

The deterministic receipt is `SCALAR_INDEPENDENT_REVIEW.json`. It binds the author files, portable source snapshots, this explanation, and the independent checker. Normal replay compares the saved receipt and does not write author or review inputs. `--write` regenerates only the review receipt.

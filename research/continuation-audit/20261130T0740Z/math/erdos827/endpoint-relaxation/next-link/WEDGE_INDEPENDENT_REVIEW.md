# Independent review of the link-wedge refinement

**Result: PASS.** The universal graph argument is valid with the stated definitions. Its pair-link normalization excludes the original scalar point by exactly 1343/2 and implies the conditional bound H >= 1497. The replacement H=1521 satisfies the new inequalities and the parent numerical system. These are ordinary mathematical results and exact arithmetic checks; the retained H3 and parent problem remain unresolved.

The frozen author note is `LINK_WEDGE_REFINEMENT.md`, SHA256 `8aa19057d93629b8d4e25b9cf24b8e2554841070fddf50961860efd3703a8fde`. No author file or previously frozen review was changed. The independent receipt binds the author note, checker, certificate, manifest, and the exact parent source and review files.

## 1. The graph lemma and the delicate block step

All degrees and induced-path counts in the proof refer to the original finite simple graph. Removing components and blocks partitions the accounting; it does not mean recomputing degrees in a smaller induced graph.

For a degree-six vertex v with one unordered nonadjacent neighbor pair and no high-degree neighbor, the closed neighborhood H has seven vertices and precisely one missing edge ab. Its other five vertices have six neighbors inside H. The hypothesis at v prevents any of those neighbors from having higher degree, so all five have degree exactly six and no neighbors outside H. Each has closed neighborhood H and local induced-path count one.

The two missing-edge endpoints have five neighbors inside H and total degree five or six. A degree-five endpoint has local path count zero. A degree-six endpoint has exactly one outside neighbor; that neighbor is adjacent to none of the five core vertices. Its local path count is therefore exactly five. If z endpoints have degree five, the total local path count on H is 15-5z. The claimed block charge has slack

\[
(15-5z)+(9/2)z-14=1-z/2\ge0.
\]

Disjointness is valid. A core has degree/path pair (6,1), whereas a port has (5,0) or (6,5), so a vertex cannot play both roles. Two blocks sharing a core must have the same closed neighborhood. If distinct blocks shared only a port, their five-vertex cores would both lie in a neighbor set of size at most six. They would intersect, giving the same contradiction. This covers shared-port overlap rather than merely assuming it away.

After whole K7 components and these disjoint blocks have been accounted for, a degree-six vertex with no high-degree neighbor has local path count at least two. Count zero would make its closed neighborhood a complete seven-component; count one would put it in an already accounted block. Every degree-five vertex receives at least two units from the 9/2 coefficient. The remaining vertices consist of exceptional degrees and degree-six vertices adjacent to high-degree vertices. Their number is at most b+D+, with high-degree incidences counted in the original graph. This proves

\[
2|V|\le14N_7+T+(9/2)z_5+2b+2D_+.
\]

For degrees at most four, the degree penalty u(d) is at least one. At degrees five and six both charges vanish. For every integer d>=7, the exact identity

\[
16u(d)-2(d+1)=(d-7)(8d-34)\ge0
\]

proves the relaxed 16U_G charge without an upper degree restriction. Empty graphs and disconnected graphs cause no exception. K7 and K7 minus one edge both attain equality in the relaxed inequality, with different accounting terms.

## 2. Pair-link normalization

The pair links are the original 666 graphs on 35 vertices from the pinned [GP_SHADOW_K57 source](https://github.com/tharunekam/open-math-agents/blob/4a70269a65ca7e854b93d099f917d0bc956a30c7/research/erdos827-continuation/round3/shadow/GP_SHADOW_K57.md). A ground triple occurs as a link vertex three times, once for each of its pairs. Thus the sum of link vertex counts is 23310, while degree-five, exceptional-degree, degree-penalty, and high-degree sums each have that factor of three.

The path count has a different normalization. A five-set with j bad four-faces contributes exactly choose(j,2)(5-j) induced paths across all its links: select two deleted labels for bad faces and one for a good face. Hence the total T is already 3M2+6M3+6M4, without another factor of three.

Summing the graph inequality and dividing by two consequently gives exactly

\[
23310\le7N_7+T/2+(27/4)Z_5+3b_*+3D_*,
\]

and, in the relaxed form, replaces the last two terms by 24U. The coefficients 27/4 and 24 in the author note are correct.

## 3. Why the conditional H bound follows

Under U=0 all extension degrees are five or six. With x=delta=y=0, the exact degree sum fixes Z5=g=1332. The [pinned K58 procedure](https://github.com/tharunekam/open-math-agents/blob/4a70269a65ca7e854b93d099f917d0bc956a30c7/research/erdos827-continuation/round3/shadow/GP_SHADOW_K58.md) repeatedly removes maximal cliques of order at least seven. Since the original maximum link degree is now six, each such clique is an entire K7 component. Every K7 component is eventually removed before the procedure stops. Thus its selected block order really is S=7N7 in this conditional case.

The two source upper bounds reduce to N7<=M3 and N7<=M3/3+7M4/9. The weights 80/161 and 81/161 are positive and sum to one. Applying them and adding T/2 gives coefficients 3/2, 176/23, and 132/23 on M2, M3, and M4. They are bounded respectively by the coefficients of (44/23)V; the M3 and M4 comparisons are equalities. Since V=5H,

\[
23310\le8991+(220/23)H.
\]

The exact real threshold is 329337/220. It lies strictly above 1496 and at most 1497, proving the stated integer lower bound. This uses the retained geometric block bounds in addition to the new universal graph lemma. It is not asserted for arbitrary four-set families or without the displayed zero-slack assumptions. The corresponding K58 upper bound H<=1746 under F=C=0 still permits the replacement.

## 4. Independent finite checks with degree-six vertices

The independent checker uses adjacency matrices and enumerates each unordered triple to count induced paths by its unique middle. It also reconstructs the proof's blocks and verifies their internal counts, disjointness, and residual charging in every test graph. It imports no author code.

The chosen cases address the part missed by exhaustive testing on only six vertices:

- All seven-vertex graphs obtained by deleting at most three edges from K7.
- Every external-neighbor set for one added vertex attached to K7 or K7 minus one edge.
- Both-port extensions through two extra vertices, and all cross-port edges between two disjoint almost-complete blocks.
- A shared-port candidate in which the common vertex becomes high-degree, so the apparent overlapping blocks must not be removed.
- Six-regular graphs at selected orders from 9 to 35, and 35-vertex unions of K7 and K7-minus-edge components, including equality cases.

All five boundary graphs recorded in the author certificate are also recomputed and compared field by field. The author's 32,768 six-vertex enumeration is not repeated or attributed to this reviewer. Finite cases support the implementation and illuminate boundary behavior; the proof in Sections 1–3 establishes the unbounded statement.

## 5. Original point and replacement

The old right side of the new relaxed link inequality is 45277/2. Its deficit from 23310 is 1343/2. Thus actual links cannot realize that vector, even though the vector remains a correct feasible point of the previously listed scalar system.

For the replacement, independent rational computation verifies

\[
H=1521,\quad N_7=1155,\quad S=8085,\quad V=7605,\quad T=12885,
\]

and the histogram

\[
(107748,315951,5,1155,990,10048).
\]

Its three exact containment moments agree with the unchanged triple histogram. Both unreduced block bounds again equal S. The new link inequality has slack 417/2. The retained vertex/conic budget has slack 450, consistent with twice the unused clean-pair capacity. The new allocation is 2448, followed by fifteen 2673s and twenty-one 3105s; every individual apex capacity is respected.

All 77 relations in the new certificate are independently recomputed. Every row of the old 95-row system is also reconciled: the 25 rows involving changed variables are recomputed, and the 70 unchanged rows retain the independently reviewed values bound by the original receipt. The unchanged fan shapes are not redundantly rebuilt in this review.

The one-parameter family can be checked without decimal rounding. Its moments give

\[
M_0=(531150+46t)/5,\quad M_1=(637347-33t)/2,\quad
M_5=(109885-57t)/10.
\]

Together with M2=5, M3=7t, and M4=6t, integrality requires t congruent to five modulo ten. The new inequality requires t>=28623/176, lying between 155 and 165. Hence 165 is the first admissible value in this family after the excluded point. Neither the family nor the replacement is an actual four-set/link realization.

## 6. Reproduction and remaining boundary

Preserve `next-link/` inside the reviewed `endpoint-relaxation/` directory, together with the parent author files, parent review files, and `review-inputs/`. Run:

```sh
python /path/to/endpoint-relaxation/next-link/independent_wedge_review.py
```

The script uses only the Python standard library. It verifies all frozen parent and author hashes, rechecks the twelve portable source snapshots, performs the targeted graph and exact arithmetic work, and compares `WEDGE_INDEPENDENT_REVIEW.json`. `--write` regenerates only this review receipt.

The new graph constraint captures previously omitted local compatibility and strictly removes the original scalar vector. The surviving replacement still supplies no actual links, consistent bad-four-set family, global triple coloring, or Euclidean configuration. No incompatibility of all strengthened scalar solutions, Lean elaboration, official theorem acceptance, or parent closure is claimed.

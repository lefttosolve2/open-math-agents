# A three-edge path forced by strict chromatic order minimality

## Exact ordinary theorem

Let \(G\) be a finite simple triangle-free graph on \(V\), and let \(k\) be any natural number. Assume:

1. \(G\) is not \(k\)-colorable.
2. Every triangle-free graph on \(\mathrm{Fin}(n)\), for every \(n<|V|\), is \(k\)-colorable.

Then any distinct nonadjacent \(x,y\in V\) admit vertices \(a,b\) such that

\[
 G.\operatorname{Adj}(x,a),\qquad
 G.\operatorname{Adj}(a,b),\qquad
 G.\operatorname{Adj}(b,y).
\]

The requested formal conclusion is this explicit three-edge-walk formula. There is no positivity restriction on \(k\), no chromatic-number equality hypothesis, and no minimum-cover, recurrence, or catalog assumption.

## Ordinary proof

Fix distinct nonadjacent vertices \(x,y\). Suppose there is no such three-edge walk. Identify \(y\) with \(x\), using the retained vertex set

\[
 U=\{v\in V:v\ne y\}.
\]

The quotient map sends \(y\) to \(x\) and fixes all other vertices. Join two quotient vertices when some original edge has those quotient endpoints. There are no loops: an edge collapsed by identification would have to be an original loop or the excluded edge \(xy\).

This quotient is triangle-free. A quotient triangle avoiding the merged vertex would already be a triangle of \(G\). For a triangle containing the merged vertex, let its other two vertices be \(a,b\). The edge \(ab\) is an original edge. Each edge incident with the merged vertex comes from an edge incident with either \(x\) or \(y\).

If the two incident edges use the same original endpoint, they give an original triangle. If they use different endpoints, they give either \(x-a-b-y\) or its reversed-interior version \(x-b-a-y\), a forbidden three-edge walk. These exhaust the possibilities.

The retained vertex set has strictly smaller cardinality than \(V\). Relabel the quotient onto \(\mathrm{Fin}(|U|)\). The strict-order hypothesis supplies a proper \(k\)-coloring. Transport it back through the relabeling and pull it back through the quotient map. Every original edge maps to a quotient edge, so this is a proper \(k\)-coloring of \(G\), contradicting the first hypothesis. Therefore the three-edge walk exists.

## Logical boundaries and useful interpretation

Distinctness and nonadjacency are explicit. Nonadjacency is needed to make identification loopless. The proof works for \(k=0\) because it never chooses a palette element: it only transports a coloring whose existence is supplied by the hypotheses.

The strict-order hypothesis is stronger than vertex-criticality. For example, the seven-cycle is triangle-free and vertex-critical of chromatic number three, but vertices 0 and 2 have no three-edge walk between them: three steps of \(+1\) or \(-1\) have total displacement in \(\{-3,-1,1,3\}\) modulo seven, never 2. The seven-cycle does not satisfy strict order minimality because the smaller five-cycle is also not two-colorable.

For distinct nonadjacent endpoints, the three-edge walk automatically has four distinct vertices. Repetition would create a loop or the prohibited edge \(xy\). Triangle-freeness also forbids either remaining chord. Thus the ordinary argument actually produces an induced four-vertex path, although the formal guard deliberately requests only the displayed adjacency formula.

A useful subsequent consequence is that every two-edge path with distinct endpoints lies on a five-cycle: triangle-freeness makes its endpoints nonadjacent and prevents its middle vertex from belonging to the newly supplied three-edge path. That consequence is not part of the current formal declaration.

## Source and duplicate audit

The exact prior source examined was:

[ColorCoverExactMinimum.lean](https://github.com/tharunekam/open-math-agents/blob/6da8ace79d098f3a0f1305c2bdd533a93901227b/research/math-fleet/workers/w02/runs/20261130T051825Z/color-cover/ColorCoverExactMinimum.lean)

- Git blob: **bf8df4708fb2b379458a2e062a80432a29af78ae**
- SHA-256: **d2f938656c0f4f355a9ca512c64949e9e5011037b76790ee746f0d485e288282**
- Length: **26,499 bytes**

Its nineteen helper theorems contain no identification, quotient, walk, or path result of this kind. Its checked **deletion_colorable_of_order_minimality** supplies the relevant implementation pattern: Fintype.card_subtype_lt, overFin/overFinIso, triangle-free transport via a graph copy, and colorability transport via an isomorphism. This is a scoped duplicate check of the specified source, not a claim of global novelty.

The subsequently published w02 source was also read in full at its exact immutable commit:

[Erdos1013NormalizedClosed.lean](https://github.com/tharunekam/open-math-agents/blob/0afcdae17c39aa488a2d869c0ec219174653338b/research/math-fleet/workers/w02/normalized-closed/Erdos1013NormalizedClosed.lean), Git blob **bffa26c34332041b35510f35bf0c877cdf7b2623**.

Its eight declarations are **h3_le_card_of_le_chromaticNumber**, **independent_delete_lower**, **h3_independent_set_bound**, **h3_normalized_step**, **closed_neighborhood_delete_lower**, **h3_closed_neighborhood_bound**, **proper_induced_colorable**, and **h3_normalized_step_add**. They concern chromatic order bounds, independent-set deletion, normalized growth inequalities, and closed-neighborhood/proper-induced-subgraph bounds. None states identification, a forced three-edge walk, a five-cycle consequence, or false-twin exclusion. The new identification stage remains complementary to these inspected declarations. A result about proper induced subgraphs alone would not supply the present hypothesis for arbitrary smaller quotient graphs; the full strict-order premise remains explicit.

## Coordination and verification

The quotient construction and triangle-free/coloring-transport helper are owned by verification_setup in a separate directory. This package owns the outer strict-order/cardinality contradiction and an independent full-type guard. Pending PR53 files are untouched.

The ordinary theorem, edge cases, outer implementation, and independent full-type guard were reviewed by review_erdos386 with a PASS verdict. The materialized quotient wrapper was checked against the agreed signature, and its triangle/edge/coloring argument was separately reviewed. Formal elaboration and hosted verification are still required. No remote write, catalog claim, or worker-state mutation is made by this package.


# Conditional minimum-cost graph normalization

## Status

**Uncompiled candidate.** This extension supplies the complete conditional normalization theorem requested for a minimizing feasible graph/cover pair. It performs no catalog or worker claim, no remote mutation, and no local Lean execution.

The initial eight-helper prefix is now verified: root reported actual Lean run **46374628390**, artifact **15355683450**, all sixteen source/guard axiom closures accepted, and merge commit **119a95fc955090ef63d7ad26b9e9edebe9643fb0**. Its source SHA-256 is **1450ef0ca3a539369ca418b0f908b619ee33d7e9f856964cd4f6a7703bf64a99**. The newer dependencies and this extension still require the next hosted check.

## Precise mathematical claim

For a finite simple graph \(G\), fix a palette size \(k\) and a feasible independent color-cover count \(r\). Feasibility means that an indexed independent family \(I:\mathrm{Fin}(r)\to\mathcal P(V)\) satisfies

\[
 \forall c:G.\mathrm{Coloring}(\mathrm{Fin}\,k),\quad
 \forall a:\mathrm{Fin}\,k,\quad
 \exists j:\mathrm{Fin}\,r,\quad
 \forall b\ne a,\quad \exists x\in I_j,\ c(x)=b.
\]

Assume \(G\) is triangle-free and has chromatic number exactly \(k\). The minimum hypothesis is explicit:

For every natural \(n\), every triangle-free graph \(H\) on \(\mathrm{Fin}(n)\) with chromatic number \(k\), and every feasible independent cover count \(s\) for \(H\),

\[
 |V(G)|+r\le n+s.
\]

Under these hypotheses:

- \(G\) has no distinct vertices with equal open neighborhoods, for every \(k\).
- If \(2\le k\), every vertex of \(G\) has a neighbor.
- Consequently, for \(k\ge2\), the minimizing pair has neither false twins nor isolated vertices.

No tau function is introduced. No minimum is asserted to exist. The proof does not use a minimum-cover recurrence, an attained catalog minimum, or the asymptotic Erdős 1013 claim.

## Four new theorems

1. **smaller_feasible_base_contradicts_bound** relabels any smaller finite competing base onto Fin n using the checked overFin/overFinIso pattern. Triangle-freeness, exact chromatic number, and cover feasibility transfer across the isomorphism. The minimum hypothesis gives \(m+r\le n+r\); canceling \(r\) contradicts \(n<m\).

2. **minimizing_cover_pair_no_false_twins** invokes the sibling false-twin fold. Deleting one twin is an exact surjective comap. The existing helpers preserve triangle-freeness and the same feasible count \(r\). Arbitrary-palette coloring equivalence implies chromatic-number equality by the two directions of chromaticNumber_le_of_forall_imp. Fintype.card_subtype_lt makes the competing base strictly smaller.

3. **minimizing_cover_pair_no_isolated_vertices** uses the sibling isomorphism identifying the original graph with the deletion graph plus one isolated Unit vertex. Cover and triangle-free transports supply a smaller feasible base. To retain exact chromatic number, write \(k=l+1\). Since \(k\ge2\), both palettes \(l\) and \(l+1\) are positive. Their colorability equivalences transfer the pair “colorable with \(l+1\), not colorable with \(l\),” and the standard exact-chromatic-number characterization closes the argument. The \(k=0\) branch is explicitly impossible.

4. **minimizing_cover_pair_normalized** combines the preceding two structural conclusions, retaining every hypothesis.

The source states the cover and minimum hypotheses literally, without using any source-side alias.

## Independent expected-type guards

Guard.lean separately defines:

- **ExpectedFeasible**, with the literal indexed independent-family and full coloring/apex quantifiers;
- **ExpectedMin**, quantifying over all graphs on Fin n and all feasible comparison counts.

These definitions do not refer to a source-side predicate. Four named full-type guards then use only the source theorem constants as proof terms. declaration_manifest.json lists the four source/guard pairs. The fixed verifier is responsible for axiom printing.

## Dependencies and assembly

The extension must be appended after:

1. The verified 19,959-byte source prefix.
2. The four normalization prerequisites.
3. The false-twin fold and isomorphism-cover transport.
4. The isolated-vertex induced decomposition.

SOURCE_AND_STATUS.json records the inspected dependency hashes. The root owns assembly and hosted verification. No earlier source file was edited by this task.

The proof uses the pinned APIs provided by the root/sibling reviews: overFin, overFinIso, Fintype.card_subtype_lt, CliqueFree.comap, chromaticNumber_congr, colorable_congr, chromaticNumber_le_of_forall_imp, and chromaticNumber_eq_iff_colorable_not_colorable. Static checks confirm four new declarations and no sorry/admit/axiom/unsafe in the extension. These static observations are not a kernel verdict.

Independent review by verification_setup passed for Extension SHA-256 **5b5f742ac5ed329ff0b4a3411f1a03c1953b6ef26c89cb9a5e41039b9aee1e56** and Guard SHA-256 **2092207eb7a7131dbe129e80d19f89169f4349fcfd719d1dcee71113f38f6e62**, with no proposed changes. It checked chromatic equality orientation, the two chromatic inequalities, graph-copy directions, common-cost cancellation, the positivity deduction, natural-number cast normalization, both isomorphism/colorability directions, and unfolding of the independent guard definitions. Actual hosted verification remains pending.


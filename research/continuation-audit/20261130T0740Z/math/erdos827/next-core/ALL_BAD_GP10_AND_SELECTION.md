# An all-bad GP10 certificate and the scope of selection repairs

## Result and exact scope

There is an explicit set of ten points in general position for which **every one of the 252 five-point subsets has two triangles with equal circumradius**. In 160 of those five-sets every such pair of triangles shares an edge. A full choice of witnesses can assign eleven different five-sets to one fixed triangle and apex while using only two partner triangles.

Thus adding the assumption that every five-set is bad does not make an arbitrary witness choice injective. It also does not ensure that each five-set has an equal-radius pair whose intersection is exactly one point. Both statements fail for an actual Euclidean configuration, rather than just an abstract coloring.

There is an essential limitation: **a different, globally injective choice of witnesses exists for this same configuration** when a resource is an unordered equal-radius triangle pair together with a chosen shared apex. The certificate includes all 252 assignments of such a choice. This example therefore does not refute an existential Hall-type repair. It does not refute a statement using n≥37, the paper's full pigeonhole threshold, or the additional dense-fan assumptions in the registered H3 target. Its largest fan has only eight triangles.

This packet is an ordinary proof with exact arithmetic certificates. It does not claim Lean acceptance, a closure of H3, a new best lower bound, or priority for the construction. In the usual definition of n₅ it does provide the elementary consequence n₅≥11: every subset of this example of size at most ten fails to contain a rainbow five-set. No conclusion about the optimal value of n₅ follows.

## 1. The ten points

Let

\[
\alpha=\frac{271+\sqrt{73921}}{240},\qquad
120\alpha^2-271\alpha-1=0.
\]

The positive root satisfies 2<α<3. For each U in {1,α,3,4,10}, take both signed parameters t=±√U and the point

\[
p(t)=(t,1/t).
\]

The certificate labels these points as follows.

| Labels | Squared parameter U | Signed parameters |
|---|---|---|
| 0, 1 | 1 | +1, −1 |
| 2, 3 | α | +√α, −√α |
| 4, 5 | 3 | +√3, −√3 |
| 6, 7 | 4 | +2, −2 |
| 8, 9 | 10 | +√10, −√10 |

All ten parameters are distinct. Every point lies on xy=1.

### General position

A line ux+vy+w=0 meets p(t) only when ut²+wt+v=0. A genuine line gives a nonzero polynomial of degree at most two. Hence three of these distinct points cannot be collinear.

If four of the points lay on a circle, write that circle as x²+y²+Ax+By+C=0. Its signed parameters would be four distinct roots of

\[
t^4+At^3+Ct^2+Bt+1=0,
\]

so their product would be 1. All our parameters have absolute value at least 1, and only two have absolute value exactly 1. Every four-point product therefore has absolute value greater than 1. This excludes concyclicity.

The script checks the same condition over all 210 four-sets using rational lower bounds for the product of squared parameters. The minimum certified lower bound is 4, strictly greater than 1. The argument proves the registered convention: no three collinear and no four concyclic.

## 2. Radius identity and the engineered equality

For three distinct signed parameters t₁,t₂,t₃, put U=t₁², V=t₂², W=t₃². The squared side length between p(t) and p(s) is

\[
(t-s)^2\left(1+\frac1{t^2s^2}\right).
\]

The square of twice the triangle area is

\[
\frac{(t_1-t_2)^2(t_1-t_3)^2(t_2-t_3)^2}{t_1^2t_2^2t_3^2}.
\]

Using R²=a²b²c²/(16 area²) and cancelling the nonzero Vandermonde factors gives

\[
4R^2(U,V,W)
=\frac{(UV+1)(UW+1)(VW+1)}{UVW}
=UVW+\frac1{UVW}+U+\frac1U+V+\frac1V+W+\frac1W. \tag{1}
\]

In particular the signs of the parameters do not affect the radius. Formula (1) also holds when two squared parameters coincide: the signed parameters remain distinct, so the cancelled factors are still nonzero. This formula is already present in the repository's [seven-point hyperbola note](https://github.com/tharunekam/open-math-agents/blob/4a70269a65ca7e854b93d099f917d0bc956a30c7/research/erdos827-continuation/round3/geometry/SEVEN_ON_A_HYPERBOLA.md), sections 1 and 6; it is not claimed as a new identity here.

The only equality needed between different magnitude types is

\[
R^2(\alpha,1,10)=R^2(\alpha,3,4).
\]

Indeed, subtracting the corresponding instances of (1) yields

\[
4R^2(\alpha,1,10)-4R^2(\alpha,3,4)
=-2\alpha+\frac1{60\alpha}+\frac{271}{60}
=\frac{-120\alpha^2+271\alpha+1}{60\alpha}=0. \tag{2}
\]

Every radius is strictly positive, so equality of squared radii is equivalent to equality of radii.

### Why every five-set is bad

If a five-set contains both representatives of one squared parameter, take those two antipodal points and any two of its other three points. Replacing the first representative by the second gives two distinct equal-radius triangles by (1). They share the edge formed by the two other chosen points.

Otherwise the five-set contains exactly one representative of each of the five squared parameters. The two triangles with magnitude types {α,1,10} and {α,3,4} are equal in radius by (2). They share precisely the α representative.

These two cases exhaust all five-sets. The proof is independent of any exhaustive numerical search. The JSON also supplies an exact witness for each of the 252 sets.

## 3. Exact collision counts

Let N_j be the number of unordered pairs of distinct equal-radius triangles whose union has j points. Exact arithmetic in Q(α) gives

\[
(N_4,N_5,N_6)=(140,152,72).
\]

There are 30 possible magnitude types among the 120 triangles: ten with three different magnitudes and twenty with one magnitude repeated twice. They have 29 different radii; the only merged types are the two in (2). The script compares all 30 types exactly, as well as checking all 120 triangle radii.

Once that exact comparison is established, the counts have a short combinatorial derivation. An ordinary group of eight sign choices for three distinct magnitudes contributes (12,12,4): two sign choices differ in one, two, or three coordinates, respectively. The eight unmerged groups therefore contribute (96,96,32). For the merged pair of groups, within-group counts contribute (24,24,8), while the 64 cross-group pairs contribute 32 to N₅ and 32 to N₆ according to whether their α signs agree. This gives (24,56,40). Each of the twenty repeated-magnitude types has exactly two triangles, contributing (20,0,0). Adding gives the displayed totals.

The five-set counts split according to the multiplicities of their squared parameters.

| Occupancy pattern | Number of five-sets | Equal-radius pairs in each | Pairs sharing exactly one vertex in each |
|---|---:|---:|---:|
| 1+1+1+1+1 | 32 | 1 | 1 |
| 2+1+1+1 | 160 | 3 | 0 |
| 2+2+1 | 60 | 8 | 2 |

For the middle row, flipping the repeated magnitude in a triangle on any two of the three singleton points supplies the three collisions. No other magnitude-type equality can occur: such a set has only four different magnitudes, whereas the engineered merge needs all five. This also proves directly that all its collisions share edges. For the last row, the four sign choices in the type with three distinct magnitudes contribute six collisions, and the two repeated-magnitude types contribute one each.

Let q(Y) count the equal-radius pairs inside Y. Let E₁ be the sum, over all apex-radius fans, of e(e−1), where e is the number of triangles in that fan. The preceding numbers obey the exact identities

\[
\sum_{|Y|=5}q(Y)=6N_4+N_5=992,
\qquad E_1=4N_4+2N_5=864. \tag{3}
\]

The factors 4 and 2 count the two orders of the triangle pair and its two or one common vertices. The accepted weighted-link source already proves the general intersection-weighted energy identity; (3) is its numerical specialization here. The maximum e for this example is 8.

## 4. A noninjective full selection and an injective alternative

### Deliberately repeated selection

Fix apex 0 and triangle T={0,4,6}. Its three other equal-radius partners at apex 0 are

\[
\{0,4,7\},\quad \{0,5,6\},\quad \{0,5,7\}.
\]

There are eleven five-sets containing T and at least one of these partner triangles. The first shared-edge partner is compatible with six five-sets; the second is compatible with six; their overlap is the one set {0,4,5,6,7}. The third partner fits only that same overlap set. Choosing the lexicographically first available partner uses {0,4,7} six times and {0,5,6} five times. Thus eleven selected five-sets give only two selected partners, and only three partners are available at all.

For all other five-sets choose the witness from section 2 and its least common apex. This defines a full selection on every five-set, not merely a partial assignment on the eleven-set family. Each selected witness is saved in the certificate.

### Globally injective alternative

Define a resource to be an unordered equal-radius pair {T,U} together with a common apex a∈T∩U. A five-set Y is adjacent to this resource when T∪U⊆Y. Resources have capacity one. For this example there are

\[
2N_4+N_5=432
\]

resources and 1,832 adjacency incidences. A deterministic augmenting-path computation constructs a matching covering all 252 five-sets. The script then verifies the resulting assignments directly: the triangles are distinct and equal in radius, both are contained in the assigned five-set, the chosen apex belongs to both, and no resource is used twice.

The certificate includes every assignment, so verifying this positive result does not require trusting the matching search. The two full selections demonstrate different claims. The first disproves automatic injectivity. The second shows that this configuration cannot disprove the existence of a better choice.

## 5. The original cardinality-dependent inference

In the inspected [Martínez–Roldán-Pensado manuscript](https://arxiv.org/pdf/1402.6276), section 3, PDF page 3, the n₅ argument starts with 37 points and all five-sets bad. Its two pigeonhole steps give a shared apex and completion pair used in at least 36 selected five-sets. It then treats their partner triangles as 36 different triangles, yielding 37 equal-radius triangles at the apex including the fixed triangle. General position permits at most 36 triangles in such a fan.

Our ten-point example does not reach that 37-point hypothesis or threshold. It refutes a size-independent justification of the distinctness step, even when all five-sets are bad. It leaves open a repair which uses cardinality or other structural consequences. The repository already records the shared-edge issue in its [original reduction](https://github.com/tharunekam/open-math-agents/blob/main/reductions/Erdos827.erdos_827.variants.n_five_le.R1.lean), Git blob b148a6f5eda651dda96e6687c9f37e4ff36b2f66.

The adjacent [shared-edge counting note](../SHARED_EDGE_COUNTING_GAP.md) gives the exact generic multiplicity: a shared-edge pair may occur in n−4 five-sets, whereas a pair whose intersection is one vertex determines its five-set uniquely. Its corrected elementary estimate proves a weaker 63-point bound, leaving the 37-point target open.

## 6. A precise remaining Hall assumption, and what it would imply

For an arbitrary general-position X with every five-set bad, construct the incidence graph from section 4. A potential repair would be the following statement:

> For every family F of five-subsets of X, the family Γ(F) of adjacent resources satisfies |Γ(F)|≥|F|.

**This general Hall condition is not proved in this packet.** It is a candidate additional lemma. The finite GP10 matching establishes it only for the particular configuration above. The existence of some witness for every five-set by itself is only the singleton case of Hall's condition and is insufficient to justify it.

If this condition held, Hall's theorem would give an injection from all five-sets into the resources. Therefore

\[
\binom n5\le 2N_4+N_5=E_1/2.
\]

At any fixed apex and radius the fan graph has maximum degree two: for a fixed chord through the apex, there are at most two circles of that radius, each containing at most one other point of X. Hence e≤n−1 and e(e−1)≤(n−2)e. Each triangle contributes to exactly three apex fans, so

\[
E_1\le3(n-2)\binom n3.
\]

Consequently the proposed Hall lemma would force

\[
2\binom n5\le3(n-2)\binom n3,
\quad\text{or equivalently}\quad
(n-3)(n-4)\le30(n-2). \tag{4}
\]

For n≥35 this is impossible. At n=35 the two sides of the first inequality in (4) are 649,264 and 647,955; at n=37 they are 871,794 and 815,850. The quadratic difference is n²−37n+72, positive at 35 and increasing thereafter. Thus a universal Hall lemma would prove n₅≤35, stronger than the stated 37 bound. This strength is a reason to keep its status explicit, rather than treating it as an implicit selection convention.

### Relation to the existing reductions

The registered remaining target is H3 in [this reduction](https://github.com/tharunekam/open-math-agents/blob/main/reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.lean), observed Git blob 1248d1e17e49d400e3e317b370a8e9fcf9a16a66. It requires 37 points, the retained excess and hull inequalities, weighted-link and fan budgets, and a vertex with two distinct radii having at least 13 triangles each. The GP10 example supplies none of those cardinality or density hypotheses.

The [weighted-link proof](https://github.com/tharunekam/open-math-agents/blob/main/proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H1.lean), observed Git blob 41b6aa1f743ae8c4347603ae90b63b2b194f8d1a, selects pairs with intersection exactly one only for five-sets containing no bad four-subset. That restriction is sound: a shared-edge collision would itself give a bad four-subset. Its general conclusion is 778554≤46D+E₁, not the stronger Hall bound. The 160 shared-edge-only sets here all contain a bad four-subset and do not contradict that proof.

The existing [K≥58 continuation](https://github.com/tharunekam/open-math-agents/blob/4a70269a65ca7e854b93d099f917d0bc956a30c7/research/erdos827-continuation/round3/shadow/GP_SHADOW_K58.md), Git blob 3f63748a71c07065b1a6f0e73883651d226dd7f6, already proves the ordinary necessary inequality 23310≤3996+(22/3)(864K−46620), excluding K≤57 while leaving larger K open. Our construction does not strengthen that inequality. Its contribution to the next core step is to eliminate two tempting size-independent repairs and to isolate a genuinely stronger, still unproved selection question.

## 7. Reproduction, provenance, and limits of the literature check

Run from this directory:

```sh
python verify_all_bad_gp10.py
```

This uses only Python's standard library. It writes `GP10_ALL_BAD_CERTIFICATE.json` deterministically. Arithmetic is in Q(α) with the exact relation 120α²−271α−1=0. The discriminant 73921 is not a square; coefficients therefore uniquely identify field elements. The inverse relation α⁻¹=120α−271 is checked. There are no floating-point comparisons or numerical tolerances.

The output contains all point labels, all 120 exact triangle radii, all 252 collision witnesses, the deliberately repeated full selection, all 252 assignments in the alternative injective selection, and the aggregate checks described above. General position is proved algebraically in section 1 and its four-set product condition is exhaustively checked. No approximation to the square-root coordinates is needed.

The primary manuscript and the repository's existing hyperbola and K≥58 notes were checked before choosing this test. A limited check also read the author's [2026 exposition on n₄](https://computoergosum.com/en/principia/erdos-827-n4.html), which discusses a different small case and reports some eight-point obstructions for k=5. That check does not establish the best known lower bound at k=5 or the priority of this ten-point construction. This packet makes neither claim. The exact construction and its selection properties stand on the proofs and replayable certificates above.

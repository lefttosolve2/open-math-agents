# Further fan incidences when triangle-component marks vanish

This note follows the independently reviewed `TWO_RADIUS_SIX_CYCLE_EXCLUSION.md` and leaves its bytes unchanged. It proves an upper multiplicity bridge for that marked count and a different restriction on pairs of fan four-cycles. The second restriction applies when there are no triangle components. Neither result closes the registered 37-point H3.

## 1. Exact upper multiplicity of the triangle-component mark

Keep the earlier definitions. A mark is (a,S,{U,V}), where U,V are distinct triangle components of G(a,S). Its contribution to P counts ordered pairs of distinct equal-radius cross edges between U and V.

Fix an ordered pair of equal-radius triangles T₁,T₂ and a common apex a. Put eᵢ=Tᵢ minus a.

If e₁={b,c} and e₂={b,d} share a vertex, then any mark containing both cross edges must put c,d in one triangle component and b in the other. The edge cd determines S uniquely as the circumradius of acd. In that fan, the components containing cd and b are uniquely determined. There is therefore at most one possible mark.

If e₁={b,c} and e₂={d,e} are disjoint, there are exactly two unordered 2+2 partitions of their endpoints that separate both edges: {b,d}|{c,e} and {b,e}|{c,d}. For either partition, its internal edge fixes S, and the two triangle components, if they exist, are unique. There are therefore at most two marks.

The uniqueness of a component is essential: a fan has maximum degree two, so a fan triangle is a whole connected component. No choice of an additional third vertex remains after the fan and an internal edge are fixed.

Let N₄,N₅ count unordered equal-radius triangle pairs with four- and five-point union. The ordered shared-apex counts are 4N₄ and 2N₅, respectively. Summing the multiplicity bounds gives

\[
P\le4N_4+4N_5=E_1+2N_5. \tag{1}
\]

This is an upper bound on how often a global pair is marked. It does not provide a lower bound on how much of E₁ is covered. Thus combining it with P≤32W still does not justify subtracting 4W from an E₁ upper bound. At the K=58 endpoint the already known bound y≤3 even permits y=W=P=0. A new coverage or forced-pattern argument is needed to use that route globally.

## 2. Full cross degree between two four-cycles forces a common center

Let U,V be two distinct four-cycle components of G(a,S). Each is a parallelogram: summing the adjacent circumcenter identity c_(i−1)+c_i=a+v_i with alternating signs around a fan four-cycle gives the equality of the two opposite vertex sums. Write h_U,h_V for their parallelogram centers, so ΣU=4h_U and ΣV=4h_V.

For another radius R, let e_R(U,V) count its fan edges crossing from U to V. The degree-two bound gives e_R≤8.

If e_R=8, all eight vertices have degree two in the cross graph. It is a disjoint union of simple even cycles (in this case one eight-cycle or two four-cycles). Apply the same alternating circumcenter identity to each cycle, using the U/V bipartition for the signs, and add. It gives

\[
\sum_{u\in U}u=\sum_{v\in V}v,
\]

and hence h_U=h_V. Therefore

\[
h_U\ne h_V\quad\Longrightarrow\quad e_R(U,V)\le7
\quad\text{for every radius }R\ne S. \tag{2}
\]

As in the earlier note, general position makes adjacent equal-radius circumcenters distinct. Their sum is the shared chord's endpoint sum; the tangent/diameter degeneracy cannot occur at a degree-two vertex. The rings are disjoint because they are different components. No assumption about convexity or the order of the eight points in the plane is used.

All sixteen cross edges have a unique radius and none has radius S. Thus, for this mark, the ordered cross-edge energy obeys

\[
\sum_{R\ne S}e_R(e_R-1)\le
\begin{cases}
86=7\cdot6+7\cdot6+2\cdot1,&h_U\ne h_V,\\
112=8\cdot7+8\cdot7,&h_U=h_V.
\end{cases} \tag{3}
\]

These are upper bounds from integer convexity; no geometric sharpness claim is made. Each different-center pair saves 26 in the corresponding marked upper bound compared with the degree-only estimate.

## 3. A quantified consequence of the actual K=58 endpoint

The existing [K58_ENDPOINT.md](https://github.com/tharunekam/open-math-agents/blob/4a70269a65ca7e854b93d099f917d0bc956a30c7/research/erdos827-continuation/round3/shadow/K58_ENDPOINT.md) at commit `4a70269a65ca7e854b93d099f917d0bc956a30c7`, Git blob `d101daa35a079415a16189ddb685aacb44bb13c3`, proves x=d₂₂≤83, in addition to its bounds on F, δ, and y. Its exact source is preserved under `followup-sources/`. This source fact is reused, not claimed as a new endpoint deduction.

Suppose t disjoint fan four-cycle components have the same center h. They supply 2t distinct antipodal pairs about h. Every two of those pairs form a nondegenerate parallelogram: collinearity would put at least three original points on one line. Its half-turn pairs the two pairs of triangular faces. Their areas are equal, and the side-length formula for circumradius shows that the ratio of the two face radii is the ratio of the two diagonal lengths. Equality would make the parallelogram a rectangle, placing all four vertices on a circle. General position excludes this. The two radius values are therefore distinct and the four-set is counted by x. This is also the geometric classification used by the existing `round2/h1/GEOMETRIC_FLAG_CAP.md`. Consequently

\[
x\ge\binom{2t}{2}.
\]

At K=58, seven such components would give x≥choose(14,2)=91>83. Every same-center cluster of disjoint fan four-cycles has size at most six.

Now consider the concrete branch in which a saturated 36-edge fan consists of nine four-cycle components. Partition those nine rings by their centers, with cluster sizes t₁,…,t_q. Each tᵢ≤6 and Σtᵢ=9. Convexity gives

\[
\sum_i\binom{t_i}{2}\le\binom62+\binom32=18.
\]

There are choose(9,2)=36 pairs of rings, so at least eighteen pairs have different centers. If P₄(a,S) denotes the sum of ordered cross-edge energies over all pairs of those nine components, (3) yields

\[
P_4(a,S)\le18\cdot86+18\cdot112=3564. \tag{4}
\]

The degree-only estimate is 36·112=4032. Thus this branch has a certified reduction of at least **468** in its marked cross-edge upper bound. More generally, for any fan with c four-cycle components and z same-center unordered component pairs,

\[
P_4(a,S)\le86\binom c2+26z. \tag{5}
\]

This applies even when y=W=0, since four-cycle rings need not be monochromatic four-sets. It is still a marked bound, not a direct improvement of F or E₁. A saturated fan can instead contain longer cycles, and the existing endpoint does not require the nine-four-cycle decomposition. These are two separate remaining limitations; neither is suppressed in (4).

## 4. Checks against the already verified examples

The GP7 Hall example has no fan four-cycle and no triangle component; both marked counts vanish. In the GP10 example, the only fans having two four-cycle components are the two apices with squared parameter α at the engineered merged radius. Both rings are centered at the origin. There are two such marks, each with four cross-radius classes of size four, and hence P₄=2·4·4·3=96. The example has ten central parallelograms. These checks respect the common-center branch of (3); they do not establish sharpness of its bound.

The earlier GP7 and GP10 packets are used only as exact checks of the definitions. They are not evidence that the 37-point endpoint or any extremal marked count is geometrically attainable.

## 5. Verification and next gap

The adjacent `verify_four_cycle_followup.py` exhausts the integer partitions used in (3)–(4), verifies the endpoint arithmetic, and reconstructs the actual fan components and cross energies from the frozen GP10 exact radii and GP7 prescribed equality classes. It imports no proof code from those packets. Its source files and exact input hashes are recorded in `FOUR_CYCLE_FOLLOWUP_CERTIFICATE.json`.

The proofs of (1)–(5) are ordinary analytic and finite-counting arguments. No Lean theorem is claimed. The useful next step would be a lower coverage estimate for the marked quantities or a structural restriction on the longer-cycle branches. The candidate claim that any five-cycle fan forces its five completion points to be rainbow has a numerical algebraic counterexample lead, but that separate lead is not a premise or a proved result of this note.

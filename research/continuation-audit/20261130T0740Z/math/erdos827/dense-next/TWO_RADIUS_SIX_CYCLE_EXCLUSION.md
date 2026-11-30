# Two radius fans: a six-cycle exclusion and an exact marked count

## Scope

Fix a point a in a planar set X in general position: all points are distinct, no three are collinear, and no four are concyclic. For a positive radius r, its fan G(a,r) has vertex set X minus a and edge uv when triangle auv has circumradius r. The exact registered H3 concerns |X|=37 and two different radii whose fans have at least 13 edges each, together with the retained counting and hull inequalities.

This note proves a further compatibility restriction between two actual fans. It does not show that two saturated fans are impossible, does not exclude every 37-point no-rainbow configuration, and makes no Lean acceptance claim. The quantitative consequence below is a marked count with an explicit remaining multiplicity issue before it could improve the retained global budget.

## 1. Exact inversion picture

Translate a to the origin and invert each other point v to v/|v|². A circle of radius r through a has center o with |o|=r and equation |v|²−2o·v=0. It becomes the line

\[
o\cdot w=1/2,
\]

at distance 1/(2r) from the origin. Thus the edges of G(a,r) are exactly the lines determined by two inverted points that are tangent to the centered circle of radius 1/(2r).

The required nondegeneracies follow from the original general-position conditions. Two inverted points and the origin cannot be collinear, since the corresponding original points and a would be collinear. Three inverted points cannot be collinear: a line not through the origin would invert to a circle through a and three original points, while a line through the origin is already excluded. Each determined line therefore corresponds to one finite, positive-radius circumcircle. No fan line contains three inverted points.

An exterior point has two tangent lines to a circle, a point on the circle has one, and an interior point has none. Consequently every fan has maximum degree two, including the tangent degeneracy. Distinct radii give different concentric tangent circles. This formulation alone does not imply a bound on the simultaneous sizes of two fans.

## 2. Circle-center identities

Suppose auv and avw are distinct triangles with the same radius R. Let their centers be c and d. They are different: otherwise a,u,v,w would lie on one circle. Both centers lie on the perpendicular bisector of av at distance R from a. The two possible centers are reflections in the midpoint of av. Hence

\[
c+d=a+v. \tag{1}
\]

The case |a−v|=2R would allow only one center and is therefore excluded when two such adjacent fan edges exist. All denominators and radii below are thus those of noncollinear triangles with ordinary finite circumcircles.

Now suppose uv, vw, wu form a triangle in G(a,S). Let c_uv,c_vw,c_wu be the corresponding three centers. Applying (1) to its three vertices gives

\[
c_{uv}+c_{vw}=a+v,\quad
c_{vw}+c_{wu}=a+w,\quad
c_{wu}+c_{uv}=a+u.
\]

It follows that c_vw=(a+v+w−u)/2. Define

\[
O=(u+v+w-a)/2.
\]

Then O−u=c_vw−a, of length S; the same holds cyclically at v,w. Thus the ordinary triangle uvw also has circumradius S and center O. In particular {a,u,v,w} is a monochromatic four-set. Conversely such a four-set gives a triangle in its fan at each of its four vertices. Each fan triangle is an entire component, by the degree-two bound.

These single-radius center identities are existing geometry. For example, the repository's older H2 proof contains `chord_sum`, `third_face_forces_fourth`, and `complete_block`. The contribution here is the following compatibility consequence for two radii.

## 3. A six-cycle cannot alternate between two triangle components

**Lemma.** Let a,v₀,…,v₅ be seven distinct points in general position. It is impossible for

1. v₀v₁v₂v₃v₄v₅v₀ to be a cycle in G(a,R); and
2. {v₀,v₂,v₄} and {v₁,v₃,v₅} to be two triangles in G(a,S).

In the two-radius application R≠S. No additional condition about their relative sizes is needed.

Let cᵢ be the center of triangle avᵢvᵢ₊₁, with indices modulo six. Equation (1) gives

\[
c_{i-1}+c_i=a+v_i.
\]

Sum these six equations with alternating signs. Each center cancels, as does a, giving

\[
v_0+v_2+v_4=v_1+v_3+v_5. \tag{2}
\]

By section 2, the two parity triangles have centers

\[
O_0=(v_0+v_2+v_4-a)/2,\qquad
O_1=(v_1+v_3+v_5-a)/2,
\]

and both have radius S. Equation (2) makes the centers equal. All six distinct completion points therefore lie on one positive-radius circle, contradicting general position. This proves the lemma.

### Cross-edge formulation

Take two different triangle components U,V of G(a,S), and let R≠S. The number e_R(U,V) of edges of G(a,R) with one endpoint in each of U,V satisfies

\[
e_R(U,V)\le5. \tag{3}
\]

Indeed, a bipartite graph on 3+3 vertices with maximum degree two has at most six edges. At six edges every vertex has degree two. A simple bipartite 2-regular graph on six vertices must be a six-cycle: components are even cycles of length at least four, and a 4+2 decomposition is impossible. Such a cycle contradicts the lemma. This proves (3) without assuming that the second fan is itself connected or saturated.

## 4. A revised marked energy count

For fixed a,S,U,V as above, all nine cross edges U×V belong to exactly one radius fan each. None belongs to S, since every vertex of U and V already has degree two in G(a,S). Write e_R=e_R(U,V) for their positive color-class sizes. Then

\[
\sum_{R\ne S}e_R=9,\qquad e_R\le5,
\]

and convexity of k(k−1), or integer partition enumeration, gives

\[
\sum_{R\ne S}e_R(e_R-1)\le5\cdot4+4\cdot3=32. \tag{4}
\]

The degree-two bound alone would give e_R≤6 and the weaker numerical bound 6·5+3·2=36. Thus (4) removes four units from the corresponding local marked upper bound. The partition 5+4 is compatible with the purely graph-theoretic degree constraints; no assertion that it is geometrically attainable is needed.

Let t_(a,S) be the number of triangle components in G(a,S), and define

\[
W=\sum_{a,S}\binom{t_{a,S}}2,
\]

where the radius sum ranges over the finitely many actual radii. Let P be the sum of the left side of (4) over these W marks (a,S,{U,V}). Then the new valid marked budget is

\[
P\le32W. \tag{5}
\]

Let y be the number of monochromatic four-sets in the retained H3 counts. Section 2 gives exactly Σ_(a,S)t_(a,S)=4y. Moreover, a mark counted by W identifies two monochromatic four-sets which intersect exactly in a and have the same radius. The unordered pair of four-sets determines the mark uniquely. Therefore

\[
W\le\binom y2,\qquad P\le32\binom y2. \tag{6}
\]

This count explicitly retains the mark. An ordered pair of triangles can contribute under more than one mark if the surrounding components change. Therefore (5) does not justify subtracting 4W from the existing unmarked E₁ bound. A further incidence or multiplicity argument connecting P to F, H, or E₁ would be needed for that step. No such argument is assumed here.

## 5. Consequences on the currently first open K=58 boundary

The existing [K≥58 proof](https://github.com/tharunekam/open-math-agents/blob/4a70269a65ca7e854b93d099f917d0bc956a30c7/research/erdos827-continuation/round3/shadow/GP_SHADOW_K58.md) already excludes K≤57. Its retained endpoint and all the numerical bounds on F, δ, y, and saturated fans below are already recorded in [K58_ENDPOINT.md](https://github.com/tharunekam/open-math-agents/blob/4a70269a65ca7e854b93d099f917d0bc956a30c7/research/erdos827-continuation/round3/shadow/K58_ENDPOINT.md), blob `d101daa35a079415a16189ddb685aacb44bb13c3`. They are reused here, not claimed as new endpoint deductions.

The counts concern a hypothetical no-rainbow GP37 set, where K counts all vertex-radius fans with at least 13 edges. In the source normalization, N=Σ_(a,r)m_(a,r)(m_(a,r)−1) is the ordered partner count and F=255078+864K−N. At each apex the fan multiplicities partition its 630 triangles, and

\[
F_a=\sum_{m\le12}m(12-m)+\sum_{13\le m\le36}(36-m)(m+24)-36,
\qquad F=\sum_aF_a.
\]

The packing lemma proves F_a≥0. Keeping this exact F in the endpoint proof's final substitutions gives

\[
23310\le3996+\frac{22}{3}(864K-46620)
-\frac{22}{3}F-3x-\frac{400}{3}\delta-\frac{4792}{3}y.
\]

Equivalently,

\[
22F+9x+400\delta+4792y
\le22(864K-46620)-57942. \tag{7}
\]

Here x=d₂₂ counts four-sets with two distinct equal-radius face pairs, δ is the nonnegative even chord deficit, and y counts monochromatic four-sets. The charged parallelograms in the source contribute to x. This is a retained version of that existing derivation, rather than an independent new lower bound on K.

At K=58, the right side is 18,882. Hence

\[
F\le858,\qquad\delta\le46\ \text{and even},\qquad y\le3.
\]

The existing packing estimate F≥53·(number of partial dense fans) permits at most 16 partial fans and therefore at least 42 saturated 36-edge fans. The subtraction of 36 per apex matters in this estimate; a raw per-fiber gap is not enough. The source's proof is as follows. If an apex has p≥6 partial fans, each contributes at least 59 to its dense loss, so F_a≥59p−36≥53p. For 1≤p≤5, one partial size at most 34 gives loss at least 116 and the other partials give at least 59 each, again enough. If all p sizes are 35, the thin mass has residue 6+p modulo 12. The thin partition bound gives loss at least (6+p)(6−p)=36−p², so F_a≥59p−p²≥53p. For p=0 use F_a≥0. Summing proves the bridge. These numerical conditions do not assert that such a configuration exists.

Applying (6) gives the additional marked boundary restrictions

\[
W\le3,\qquad P\le96,
\]

and the forbidden two-color six-cycle count is zero. The preceding unrefined local cap would have given P≤108. The exact source has no explicit two-radius six-cycle restriction: its weighted-link argument counts one-color equal-radius pairs and its fan bound uses degrees and fixed-chord collisions. Its hull inequality concerns the extreme points of X. This lemma uses compatibility between two colors and is separate from those statements. It is not asserted to be logically independent of every consequence of the full hypotheses.

The lack of a bridge from this marked count to the retained global budgets is the precise remaining obstruction for this route. In particular, the many saturated fans at K=58 need not contain the triangle-component pattern addressed by the lemma.

## 6. Source and verification boundary

The registered statement is H3 in [this reduction](https://github.com/tharunekam/open-math-agents/blob/main/reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.lean), observed blob `1248d1e17e49d400e3e317b370a8e9fcf9a16a66`. The accepted [weighted-link proof](https://github.com/tharunekam/open-math-agents/blob/main/proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H1.lean), blob `41b6aa1f743ae8c4347603ae90b63b2b194f8d1a`, proves the existing one-color energy identity and clean-five-set selection. The fan and hull hypotheses appear in the same reduction. The partial-fan packing charge is proved in [PACKING_RESIDUAL.md](https://github.com/tharunekam/open-math-agents/blob/4a70269a65ca7e854b93d099f917d0bc956a30c7/research/erdos827-continuation/round2/h1/PACKING_RESIDUAL.md), section 7.

The geometric proof above is analytic. The adjacent `verify_two_fan_counts.py` exhausts the relevant integer partitions, checks a degree-two 5+4 cross-edge coloring, and verifies every numerical bound in sections 4–5 by exact integer/rational arithmetic. It writes `TWO_FAN_COUNT_CERTIFICATE.json`. Numerical searches in other files in this directory are exploratory only and are not premises of any claim here.

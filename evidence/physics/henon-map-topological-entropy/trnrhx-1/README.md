# h_top(H|K) ≤ 0.6542706144210581 for the Hénon map at a = 7/5, b = 3/10

`run.py` certifies

  **h = h_top(H|K) ≤ ½ ln c ≤ u = 0.6542706144210581,  c = 37007711943693748 / 10¹⁶,**

for H(x, y) = (1 + y − (7/5)x², (3/10)x) and K the set of points whose full orbit is bounded
(natural logarithm, per iteration). The printed interval is `["0.46469", "0.6542706144210581"]`. Its lower end is
the rigorous lower bound of Newhouse, Berz, Grote and Makino (2008) and is not recomputed here.

In the published literature we know of, the only rigorous upper bound at these parameters is h ≤ log 2 = 0.6931…
(Newhouse 1988), as the Banff problem list (arXiv 2312.03907, §7.2.1), Galias (2019) and Anikushin–Romanov
(arXiv 2503.11150, §7) note.

This does **not** answer Banff Question 29, which asks for an algorithm that gives rigorous upper bounds for real
Hénon maps in general. This is one computation at one parameter, and the method has a hard floor. It bounds the
entropy of every invariant measure on the attractor region by its top Lyapunov exponent. The saddle fixed point
p₊ alone has exponent

  λ₁(p₊) = ln|μ_u| = 0.65427061442105807424335…,  μ_u = −1.92373885815340712…,

so no bound of this kind can go below λ₁(p₊). The certified bound ½ ln c is λ₁(p₊) + 2.07·10⁻¹⁷, and the printed
bound u = 0.6542706144210581 is λ₁(p₊) + 2.58·10⁻¹⁷ (u − ½ ln c = 5.1·10⁻¹⁸). The true value of h is believed to be
about 0.4649: periodic-orbit counts give 0.46493 (Galias–Tucker 2015, as reported by Galias 2019). So the bound is
rigorous but far from sharp.

As a by-product, the certificate shows that sup_{z∈Λ} limsup (1/n) ln‖DHⁿ(z)‖ lies in [λ₁(p₊), ½ ln c], an interval
of width 2.07·10⁻¹⁷. Here Λ is the maximal invariant set of the trapping region, and it contains the attractor. So
the largest uniform Lyapunov exponent on Λ equals ln|μ_u| to 16 digits. This is a rigorous version, on all of Λ, of
the ≈ 0.65427 bound on the largest uniform Lyapunov exponent of the attractor that Anikushin and Romanov computed
on sample grids without interval arithmetic.

## Notation

- a = 7/5, b = 3/10. DH(x, y) = A(x) = [[−2ax, 1], [b, 0]] depends only on x, and det A(x) = −b for all x.
- The fixed points are p± = (x±, b x±) with x± = (−7 ± √609)/28: p₊ ≈ (0.63135, 0.18941) and
  p₋ ≈ (−1.13135, −0.33941).
- A box (k, i, j) is the closed square [i/2ᵏ, (i+1)/2ᵏ] × [j/2ᵏ, (j+1)/2ᵏ], where i and j are integers. All box
  computations in `run.py` use Python integers.
- hull(H(B)) is the exact rational bounding box of H(B). For B = (k, i, j) it is
  [1 + j/2ᵏ − a·max(i², (i+1)²)/4ᵏ, 1 + (j+1)/2ᵏ − a·min(i², (i+1)²)/4ᵏ] × [b·i/2ᵏ, b·(i+1)/2ᵏ].
  The interval [i, i+1] never has 0 in its interior, so the extreme values of x² over it are at its endpoints.

## Step 1. Escape lemma: K ⊂ S = [−10/7, 10/7] × [−3/7, 3/7]

Let z ∈ K have orbit (xₙ, yₙ), n ∈ ℤ, and let M = supₙ |xₙ| < ∞. Since yₙ = b xₙ₋₁, we have
xₙ₊₁ = 1 + b xₙ₋₁ − a xₙ², so a xₙ² = 1 + b xₙ₋₁ − xₙ₊₁ ≤ 1 + (1 + b)M for every n. Taking the supremum gives
aM² − (1+b)M − 1 ≤ 0. This polynomial is (7M − 10)(2M + 1)/10, an identity `run.py` checks at five points. Since
2M + 1 > 0, M ≤ 10/7, and then |yₙ| = b|xₙ₋₁| ≤ 3/7. So K ⊂ S. Also K = ⋂ₙ∈ℤ Hⁿ(S) is compact and H(K) = K.

## Step 2. Trapping quadrilateral

T is the convex quadrilateral with vertices (−133/100, 42/100), (132/100, 133/1000), (1245/1000, −14/100) and
(−106/100, −50/100). For each edge e it has an outward normal nₑ and a line nₑ·z = rₑ. `run.py` checks the following
in exact `Fraction`s:

1. For each edge line, the two vertices on it give equality and the other two satisfy nₑ·v < rₑ strictly. So T is
   the intersection of the four closed half-planes nₑ·z ≤ rₑ.
2. For each edge e′ and each edge line e, the quadratic t ↦ nₑ·H(z_{e′}(t)) − rₑ is negative on [0, 1]. Here
   z_{e′}(t) parametrizes edge e′, and the maximum is taken over t = 0, t = 1 and the vertex of the parabola. So
   H(∂T) ⊂ int T. The smallest distance found is 7.48·10⁻⁴.
3. The x-component n_{e,x} ≠ 0 for every edge.

The function fₑ(z) = nₑ·H(z) = n_{e,x}(1 + y − ax²) + n_{e,y} b x has ∂fₑ/∂y = n_{e,x} ≠ 0, so it has no critical
point. Its maximum over the compact convex T is therefore attained on ∂T, where it is < rₑ. Hence **H(T) ⊂ int T**.
`run.py` also checks T ⊂ (−3, 3)², which is used in step 4.

Let Λ = ⋂_{n≥0} Hⁿ(T). It is compact, H⁻¹(Λ) = Λ, and Λ ⊂ K, because the full orbit of a point of Λ stays in T.

## Step 3. Invariant measures that do not live on Λ have zero entropy

Let μ be an ergodic invariant probability measure on K.

**(a) μ(T) > 0.** Since H^{n+1}(T) ⊂ Hⁿ(T) and μ(Hⁿ(T)) = μ(T), we get μ(Λ) = μ(T) > 0. Λ is invariant, so
ergodicity gives μ(Λ) = 1.

**(b) μ(T) = 0.** Then μ(Hⁿ(T)) = 0 for every n ∈ ℤ, so μ-almost every point has its whole orbit in S ∖ T. So μ is
carried by I = Inv(S ∖ int T), the set of points whose full orbit stays in S ∖ int T.

*Pruning (exact).* At level 5, `run.py` takes every box in the integer index range of S, i ∈ [⌊−10·2ᵏ/7⌋, ⌊10·2ᵏ/7⌋]
and similarly for j, except the boxes strictly inside int T. A box is strictly inside int T when all four corners
satisfy all four strict inequalities. These boxes cover S ∖ int T.

The graph on these boxes has an edge B → B′ whenever B′ meets hull(H(B)). If z ∈ I ∩ B, then H(z) ∈ I lies in a box
B′ with B → B′, and H⁻¹(z) ∈ I lies in a box B″ with B″ → B. So repeatedly deleting boxes that lack a predecessor or
a successor never deletes a box that meets I.

`run.py` then subdivides, drops children outside the index range of S or strictly inside int T (neither kind meets
S ∖ int T), and prunes again, up to level 10. Three boxes of side 2⁻¹⁰ remain, all inside N = {x₀ ≤ x ≤ x₁}, where
[x₀, x₁] = [−113135/100000 − 1/100, −113135/100000 + 1/100]. So every point of I has its full orbit in N ∩ S.

*Cone condition (exact).* For z, w ∈ ℝ², H(z) − H(w) = M(ξ)(z − w) exactly, where M(ξ) = A(ξ) and
ξ = (x_z + x_w)/2, because H is quadratic in x only. If z, w ∈ N, then ξ ∈ [x₀, x₁].

Work in the rational coordinates v = E⁻¹(z − w), with E = [[3.2598, −0.0920], [0.3, 0.3]], approximate eigenvectors
of DH(p₋). Since det M(ξ) = −b is constant, **M(ξ)⁻¹ = (1/det) adj M(ξ) = [[0, 1/b], [1, 2aξ/b]] is affine in ξ**,
just as M(ξ) is. So E⁻¹M(ξ)E and E⁻¹M(ξ)⁻¹E are both affine families [[p, q], [r, t]](ξ) on [x₀, x₁]. For such a
family, |q|, |r| and |t| are convex, so their maxima are at the endpoints. If p has the same nonzero sign at both
endpoints, |p| is affine and its minimum is at an endpoint.

`run.py` checks at the two endpoints:

- Forward: g = min|p| − max|q| = 3.23 > 1 and max|r| + max|t| ≤ g.
- Backward, with the coordinates exchanged: the same inequalities hold with g = 10.68.

So C_u = {|v₂| ≤ |v₁|} is mapped into itself by every E⁻¹M(ξ)E, with |v₁| multiplied by at least 3.23. And
C_s = {|v₁| ≤ |v₂|} is mapped into itself by every E⁻¹M(ξ)⁻¹E, with |v₂| multiplied by at least 10.68.

Suppose z ≠ w were both in I. Then dₙ = E⁻¹(Hⁿz − Hⁿw) ≠ 0 lies in C_u or C_s, and |dₙ| → ∞ as n → +∞ or as
n → −∞. That contradicts boundedness, since both orbits stay in S. So **I has at most one point**. In case (b), μ is
then a Dirac mass at a fixed point, and h_μ = 0.

## Step 4. Ruelle's inequality, through a smooth extension to the torus

H is a polynomial map, so it is not C¹ at ∞ on the sphere ℝ² ∪ {∞}. That rules out using the one-point
compactification. Instead:

1. Take χ ∈ C^∞(ℝ²) with χ = 1 on [−3, 3]² and supp χ ⊂ (−5, 5)², and set H̃ = χ·H. Then H̃ = H on [−3, 3]² and
   H̃ = 0 outside (−5, 5)².
2. Let π: ℝ² → 𝕋² = ℝ²/20ℤ², and define F: 𝕋² → 𝕋² by F(π(z)) = π(H̃(z)) for z ∈ [−10, 10)². F is well defined and
   C^∞. On π((−10, 10)²) it is π∘H̃∘(π|)⁻¹. On π({max(|x|, |y|) > 5}), an open set that contains the seams, it is
   constant.
3. On T ⊂ (−3, 3)², π is injective, F∘π = π∘H, and DF(π z) = DH(z).

For ergodic μ with μ(Λ) = 1, ν = π_*μ is F-invariant, and π is an isomorphism, so h_ν(F) = h_μ(H) with the same
Lyapunov exponents λ₁ ≥ λ₂. Ruelle's inequality for C¹ maps of compact manifolds (Ruelle 1978) gives
h_ν(F) ≤ ∫ Σᵢ λᵢ⁺ dν. Also λ₁ + λ₂ = ∫ ln|det DH| dμ = ln(3/10) < 0, so λ₂ < 0. Therefore

  **h_μ(H) ≤ max(λ₁(μ), 0)  for every ergodic μ on Λ.**

## Step 5. The exact integer certificate: ‖DHⁿ(z)‖ ≤ C·c^{n/2} on Λ

**(a) Cover of Λ.** Start from the boxes at level 6 that are not separated from T by one of its edge lines. This is
a superset of the boxes that meet T, so it covers T ⊇ Λ. Then, at each level up to 10, subdivide and select:
C ← {B ∈ C : B meets hull(H(B″)) for some B″ ∈ C}, until stable.

If ⋃C ⊇ Λ and z ∈ Λ ∩ B, then z = H(z′) with z′ ∈ Λ ∩ B″ for some B″ ∈ C, so B is kept. Hence ⋃C ⊇ Λ survives
every step. The result is 38,519 boxes of side 2⁻¹⁰, computed in pure Python integers.

**(b) Refinement around p₊ (cover completeness by construction).** For k = 10, …, 61, every leaf of level k in the
7×7 window of level-k boxes centred on the box containing p₊ is replaced by its four children. This is pure
quadtree subdivision: no box is ever deleted, so the union of the leaves equals the union of the level-10 cover and
contains Λ. The window centre is computed exactly with integer square roots, but its position affects only
efficiency, never validity.

The result has 46,082 leaves:

- 38,490 at level 10
- 74 at level 11 and 119 at level 12
- 147 at each of levels 13 to 61
- 196 at level 62, which are boxes of side 2⁻⁶² ≈ 2.2·10⁻¹⁹

**(c) Edges (every true transition is an edge).** B → B′ is an edge exactly when the leaf B′ meets hull(H(B)).
`run.py` finds all such leaves for every leaf. It starts from the level-10 boxes in the hull's index range, using
exact integer floor and ceiling, and descends the quadtree into every child that meets the hull. It then confirms
every list with an independent brute-force recount of all leaves against the hull at the common resolution 2⁻⁶².
There are 261,278 edges.

If z ∈ Λ ∩ B, then H(z) ∈ Λ lies in some leaf B′, and H(z) ∈ hull(H(B)), so B → B′ is an edge. Every orbit
z, H(z), …, Hⁿ(z) in Λ therefore follows a path B₀ → B₁ → … → Bₙ of the graph, where Bₘ is any leaf containing Hᵐ(z).

**(d) The inequality, checked in integers.** Each leaf B carries an integer symmetric matrix P_B = (p₀₀, p₀₁, p₁₁).
`run.py` checks:

- p₀₀ > 0 and p₀₀p₁₁ − p₀₁² > 0 for all 46,082 matrices;
- for every edge B → B′ and both x-endpoints x ∈ {i/2ᵏ, (i+1)/2ᵏ} of B = (k, i, j):
  c·P_B − A(x)ᵀ P_{B′} A(x) ⪰ 0.

Write Ã = 10·2ᵏ·A(x) = [[−28i′, 10·2ᵏ], [3·2ᵏ, 0]], which has integer entries for x = i′/2ᵏ. The condition is that
R = c_num·100·4ᵏ·P_B − c_den·ÃᵀP_{B′}Ã satisfies R₀₀ ≥ 0, R₁₁ ≥ 0 and R₀₀R₁₁ − R₀₁² ≥ 0. That makes 522,556 checks,
all in Python integers of up to about 700 bits.

*Endpoint checks suffice.* For fixed v, x ↦ vᵀ(cP_B − A(x)ᵀP_{B′}A(x))v = c·vᵀP_Bv − |P_{B′}^{1/2}A(x)v|² is concave,
because A(x)v is affine in x. Its minimum over [i/2ᵏ, (i+1)/2ᵏ] is therefore at an endpoint. So the condition holds
at the x-coordinate of every point of B.

*Consequence.* For z ∈ Λ, v ∈ ℝ² and vₘ = DHᵐ(z)v along the path Bₘ,

  vₘ₊₁ᵀ P_{Bₘ₊₁} vₘ₊₁ = vₘᵀ A(xₘ)ᵀ P_{Bₘ₊₁} A(xₘ) vₘ ≤ c · vₘᵀ P_{Bₘ} vₘ,

so vₙᵀP_{Bₙ}vₙ ≤ cⁿ v₀ᵀP_{B₀}v₀. With α = min_B λ_min(P_B) > 0 and β = max_B λ_max(P_B), taken over finitely many
boxes, this gives ‖DHⁿ(z)‖ ≤ (β/α)^{1/2} c^{n/2} for all z ∈ Λ and n ≥ 0. So λ₁(μ) ≤ ½ ln c for every invariant μ on
Λ, by the Furstenberg–Kesten / Oseledets limit.

*Why potentials are harmless.* P_B = 2¹⁶⁰·e^{−2φ_B}·(metric of B). The scalar potentials φ_B are simply part of the
positive definite matrix P_B. They change only the constant (β/α)^{1/2}, never the exponent. They are also
necessary. In any fixed metric, the one-step growth near the fold exceeds the target, and only the cycle averages
are below it. The potentials (longest-path values, Bellman–Ford) move the excess of one step onto the next.

## Step 6. The logarithm

½ ln c ≤ u is equivalent to c ≤ e^{2u}. Since 2u > 0, e^{2u} ≥ Σ_{m≤60} (2u)ᵐ/m!, and `run.py` checks c ≤ Σ_{m≤60}
(2u)ᵐ/m! in exact `Fraction` arithmetic. Here c − μ_u² = 1.53·10⁻¹⁶ and e^{2u} − c = 3.76·10⁻¹⁷.

## Conclusion

By the variational principle on the compact system (K, H) (e.g. Walters, Thm 8.6) and ergodic decomposition,
h = sup h_μ over ergodic μ on K. In case (b), h_μ = 0. In case (a), h_μ ≤ max(λ₁, 0) ≤ ½ ln c, since c > 1. Hence

  h ≤ ½ ln c = 0.65427061442105809492… ≤ 0.6542706144210581.

## How the certificate data are found (proposals, not trusted)

- **Why the refinement is needed.** p₊ ∈ Λ, so any valid c has c ≥ μ_u² = 3.70077119436937464696…, leaving a window
  of only 1.9·10⁻¹⁶ below e^{2u}. The self-edge of the leaf containing p₊ is checked at its right endpoint x_hi > x₊,
  where the unstable eigenvalue is larger: d ln|μ_u(x)|/dx = a/√(a²x² + b) = 1.346 at x₊. So the leaf at p₊ needs
  x_hi − x₊ ≲ 1.5·10⁻¹⁷, which means side 2⁻⁵⁶ or smaller. The level-62 boxes give a wide margin.
- **Spurious cycles.** When boxes are not small compared with their distance to p₊, the box graph has cycles near p₊
  that real orbits do not have, since μ_u < 0 makes orbits jump sides. Such a cycle at level k would cost about
  1.35·2⁻ᵏ, far more than the available slack. With a 7×7 window per level, every leaf outside the innermost window
  is at least three of its own side lengths from p₊.
  `run.py` computes the strongly connected components of the graph restricted to the refined region. The only
  cycles there are among 8 leaves of side 2⁻⁶² next to p₊ (the "core", 30 edges). Their largest one-step weight
  exceeds λ₁(p₊) by 5.7·10⁻¹⁹, well below ½ ln c − λ₁(p₊) = 2.07·10⁻¹⁷.
- **Metrics.** Outside the core, the metric is the normalized finite-time Lyapunov metric
  Σ_{m<18} e^{−2mλ₁}(DHᵐ)ᵀQ(DHᵐ) at the box centre, in floats. Q is the eigenbasis metric of DH(p₊). In the core it
  is the same metric at p₊, computed with 80-digit `decimal`. The condition numbers are at most 52.
- **Potentials.** Bellman–Ford longest paths use edge weights w(B→B′) − ½ ln c + 10⁻⁶ in floats, where w is the log of
  the generalized norm at the worse endpoint. Core edges get weight 0, which forces φ to be monotone along them, so a
  core edge needs only w < ½ ln c. Bellman–Ford converges in 99 sweeps, with φ ∈ [0, 0.935]. A margin of 10⁻³ per
  edge still converges, but 3·10⁻³ does not, so cycles that leave the core have plenty of deficit.
- **Integer matrices.** P_B = round(2¹⁶⁰·e^{−2φ_B}·metric) has entries of 158 to 160 bits. Outside the core these are
  exactly scaled floats; in the core they are rounded from 80-digit decimals. Every edge check outside the core has a
  margin of about 10⁻⁶ in the logarithm. Every core check has a margin of about 2·10⁻¹⁷, against an integer rounding
  of 2⁻¹⁵⁰. So the certificate does not depend on the last bits of the floating-point library.

## Error analysis

There is no rounding in any step the bound depends on. Steps 1, 2, 3, 5 and 6 use only Python `int` and
`fractions.Fraction`: the escape constants, the trapping and convexity checks, the pruning, the cone inequalities,
the cover, the refinement, the edge enumeration, the positive-definiteness and PSD checks, and the Taylor bound.

numpy `int64` appears only in the redundant brute-force recount of the edges, and there all magnitudes are asserted
to be below 1.5·2⁶². Floating point (numpy, `math`) and `decimal` only *propose* the matrices P_B. A bad proposal can
only make an exact check fail, in which case `run.py` exits with status 1 and prints no interval.

The only inputs from outside the program are the theorems cited: Ruelle's inequality, Oseledets / Furstenberg–Kesten,
the variational principle, and the lower bound 0.46469 of Newhouse et al.

## Numbers and runtime

| step | result |
|---|---|
| 2 | H(∂T) ⊂ int T, smallest distance 7.48·10⁻⁴ |
| 3 | 1,179 boxes of S ∖ int T at level 5, pruned to 3 boxes at level 10 near p₋; cone gains 3.23 forward, 10.68 backward |
| 5a | 38,519 boxes (level 10) |
| 5b | 46,082 leaves, 2,521 subdivided boxes, 261,278 edges, confirmed by the independent recount |
| 5c | core of 8 leaves and 30 edges; Bellman–Ford 99 sweeps; potentials in [0, 0.935] |
| 5d | 46,082 PD checks and 522,556 edge PSD checks, 0 failures |
| 6 | c ≤ Σ_{m≤60} (2u)ᵐ/m! |

A run takes about 8 s on one core of a 3.7 GHz Xeon W-2145 (Python 3.10.6 with numpy 2.2.6; also tested with
Python 3.12.13 and numpy 2.5.5). The operating system reports a peak resident memory (peak working set) of about
100 MB and a peak private memory of about 125 MB, far below the 2 GB limit. The time is spent on the cover
(4 s), the edges and their recount (1.6 s), the proposals (0.7 s) and the exact checks (0.7 s). It needs only the
standard library and numpy; mpmath is not used.

## Negative controls (built in)

| command | what changes | result |
|---|---|---|
| `python run.py --control` | c = 37007711943693746/10¹⁶, which is 4.7·10⁻¹⁷ below μ_u² | **fails**: 60 of 522,556 edge checks fail, all on level-62 leaves at p₊; exit 1 |
| `python run.py --control-u` | u = 0.65427061442105, which is below λ₁(p₊) | **fails**: all integer checks pass, but c ≤ e^{2u} fails; exit 1 |
| `python run.py --coarse` | no refinement (uniform 2⁻¹⁰ boxes) | **fails**: Bellman–Ford diverges and 76,533 of 404,058 edge checks fail; exit 1 |

The first control must fail for any choice of matrices. A PSD self-edge cP − A(x)ᵀPA(x) ⪰ 0 with P ≻ 0 forces
c ≥ spectral radius of A(x) squared, and at the right endpoint of the box containing p₊ that exceeds μ_u². The
second must fail because no rational c satisfies μ_u² ≤ c ≤ e^{2u} when u < λ₁(p₊).

## Checks I ran (not part of run.py)

- An independent re-check of the PSD condition in `Fraction` arithmetic, computing c·P_B − A(x)ᵀP_{B′}A(x)
  directly, on 3,803 edges: all edges out of level-62 leaves, all edges at the leaf containing p₊, and 3,000 random
  edges. No failures.
- The self-edge of the leaf containing p₊, where x_hi − x₊ = 2.06·10⁻¹⁹, passes for c ≥ μ_u² + 2.05·10⁻¹⁸ and fails
  below that (bisection in `Fraction`s). That threshold is exactly the squared spectral radius of A(x_hi), so the
  metric of p₊ is optimal there. The certificate's c is 1.53·10⁻¹⁶ above μ_u².
- A floating-point attractor orbit of 400,000 points: every point lies in a leaf, and every transition between
  level-10 leaves is an edge of the graph.
- Without the refinement (`--coarse`), the self-edge of the level-10 leaf containing p₊ already has weight
  λ₁(p₊) + 1.346·(647/1024 − x₊) ≈ λ₁(p₊) + 6.5·10⁻⁴. So no potentials can exist, and the refinement is essential.

## Running it

`python run.py`. It uses Python 3 and numpy, writes no files and needs no network. Progress goes to stderr, and the
last line of stdout is `{"interval": ["0.46469", "0.6542706144210581"]}`.

## References

- S. Newhouse, Entropy and volume, Ergodic Theory Dynam. Systems 8* (1988) 283–299. Gives h_top ≤ log 2 for
  injective quadratic maps of the plane.
- S. Newhouse, M. Berz, J. Grote, K. Makino, On the estimation of topological entropy on surfaces, Contemp. Math.
  469 (2008) 243–270. Gives h > 0.46469.
- Hénon maps: a list of open problems, arXiv:2312.03907 (2023), §7.2.1 (Question 29).
- Anikushin and Romanov, arXiv:2503.11150 (2025), §7. A non-rigorous ≈ 0.6543 bound for the attractor.
- Z. Galias, On topological entropy of finite representations of the Hénon map, Int. J. Bifurcation Chaos 29(13)
  (2019).
- Z. Galias, W. Tucker, Is the Hénon attractor chaotic?, Chaos 25 (2015), doi:10.1063/1.4913945.
- G. Froyland, O. Junge, G. Ochs, Rigorous computation of topological entropy with respect to a finite partition,
  Physica D 154 (2001).
- D. Ruelle, An inequality for the entropy of differentiable maps, Bol. Soc. Brasil. Mat. 9 (1978) 83–87.
- P. Walters, An Introduction to Ergodic Theory, Springer GTM 79 (1982), Thm 8.6 (variational principle).

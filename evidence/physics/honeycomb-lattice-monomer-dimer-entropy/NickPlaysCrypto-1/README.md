# Honeycomb monomer–dimer entropy to 104 rounded decimal places

This is an extension of stalkermustang’s [PR 222235, pinned witness and verifier](https://github.com/lefttosolve2/open-math-agents/tree/1737f6a5262e6a0c7c76ea9459618f34f70f9bce/evidence/physics/honeycomb-lattice-monomer-dimer-entropy/stalkermustang-1). Credit for the two rank-196 rational matrices, the three exact dominant-eigenvalue certificates, and the 103-place enclosure belongs to that contribution. This extension adds a cylinder-to-plane error estimate, a polynomial in the row transfer that bounds its negative eigenvalues, and a two-sided use of the trial variance. The endpoints are in `claim.json`. Run `python -I run.py` with the catalogue’s NumPy dependency. The quantity is the natural logarithm of the number of matchings per vertex in the thermodynamic limit, at unit activity. [Contract](https://lefttosolve.com/physics/p/honeycomb-lattice-monomer-dimer-entropy)

## The cylinder and the witness

Use a brick-wall cylinder of 2m columns, m = 192, periodic horizontally, arbitrarily long vertically. For upper and lower masks x,y of length m, let R(x,y) count the matchings on a single horizontal cycle after deleting sites incident on the selected vertical edges. Its entries equal the trace of the product of the site matrices T₀ = [[1,1],[1,0]], T₁ = [[1,0],[0,0]] in alternating order x₁,y₁,…,xₘ,yₘ. This follows by summing over the incoming and outgoing horizontal bond at each remaining site. Consecutive rows transfer by R and its transpose. R has strictly positive entries.

Let U cyclically shift masks by one cell. Rotating the product shows R commutes with U and Rᵀ equals R times U or its inverse, depending on the shift convention. Thus R is normal and acts as a real symmetric matrix on the translation-invariant subspace. Its positive Perron eigenvector is translation-invariant by uniqueness. Its eigenvalue λ is also the largest singular value by normality. The positive two-row transfer RRᵀ gives the infinite-cylinder entropy hₘ = log(λ)/(2m), since two rows have 4m sites.

For the earlier contribution's real cyclic trial vector f, put D = ⟨f,f⟩, N = ⟨f,Rf⟩, S = ⟨Rf,Rf⟩. The cyclic trace defining f makes it translation-invariant. The unchanged spectral routines enclose D,N,S using the witness’s three contractions. Each isolates a single positive eigenvalue by an integer-checked Gershgorin separation and bounds the remaining terms in the m-th power trace. Floating point proposes a basis vector. The decisive residual, row bounds and final comparisons use integers. Write θ = N/D and V = S/D − θ². The implementation obtains t ≤ θ ≤ u and vₗ ≤ V ≤ vᵤ with t and vₗ strictly positive. The full derivation of these three inputs is in the [pinned witness description](https://github.com/lefttosolve2/open-math-agents/blob/1737f6a5262e6a0c7c76ea9459618f34f70f9bce/evidence/physics/honeycomb-lattice-monomer-dimer-entropy/stalkermustang-1/README.md).

## A two-sided cylinder error

For a finite graph of maximum degree three, its per-site log matching count is the average of ½ log(1+z²) over the roots z of its matching polynomial. All roots satisfy z² ∈ [0,8]. The even moment of order 2j counts length-2j closed walks on the self-avoiding-walk tree, averaged over its root site. A tree walk of that length reaches depth at most j. These facts pass to the free-rectangle and long-cylinder limits because the fraction of vertices at bounded distance from a free boundary vanishes. [Abért, Csikvári and Hubai, Sections 2 and 3](https://arxiv.org/pdf/1405.6740)

The quotient identifying horizontal displacements of 2m preserves the rooted path tree through depth 2m−1. Lattice walks lift uniquely once their starting point is fixed. If a simple path acquired a repeated vertex upon projection, the intervening subpath would have nonzero horizontal displacement divisible by 2m and length at least 2m. Hence the plane and cylinder integrate identically every polynomial of degree at most 2m−1 in z².

For z² = 4+4cos(φ), the integrand is log(2) + Re log(1+exp(iφ)/2). The terms of its logarithm series are polynomials in cos(φ) of the corresponding degree. Truncation at j = 2m−1 leaves absolute error at most 1/[(2m)2^(2m−1)] by summing the geometric tail. The two probability measures therefore give

    |h − hₘ| ≤ ε = 2/[(2m)2^(2m−1)].

The program uses ε on both sides.

## Bounding the other eigenvalues

Normalize eigenvalues of R by t and write z₁ = λ/t ≥ 1. Other eigenvalues can be complex outside the translation-invariant subspace. Define Zₚ,ᵩ = tr(Rᵖ (Rᵀ)ᵠ). Normality gives Zₚ,ᵩ/t^(p+q) = Σ zᵖ conjugate(z)ᵠ. These traces are real, with Zₚ,ᵩ = Zᵩ,ₚ.

The integer bounds on Z₄,₄ give Z₄,₄/t⁸ < 1 + (217/1000)⁸. Subtracting the Perron contribution bounds every other eigenvalue in modulus by 217/1000 on this scale. To improve the bound on *negative real* eigenvalues, set a = 11/100, b = 103/1000 and F(z) = |z|⁴ |z−a|⁴. The program expands Σ F(z) using the six distinct mixed traces for 2 ≤ p,q ≤ 4 and verifies

    Σ F(z) − (1−a)⁴ < b⁴(b+a)⁴.

The leading term is at least (1−a)⁴, and all terms are nonnegative. A real eigenvalue z ≤ −b would by itself exceed or reach the right-hand side. Consequently every nonleading eigenvalue in the trial’s subspace lies in [−bt,ct], with c = 217/1000.

## Computing the mixed traces

In each of p+q layers and each two-site cell, x,y are horizontal bonds at the left and right boundaries. The vertical bits h,e connect this layer to its predecessor and successor. In a forward layer the local weight is zero unless h+x ≤ 1 and e+y ≤ 1. If allowed, its weight is two when all four bits are zero (the internal horizontal edge can be chosen) and one otherwise. A transposed layer interchanges x,y in these tests. Multiplying these two-index vertical matrices in layer order and tracing over the closing bit produces a transverse transfer M(x_mask,y_mask). Closing the horizontal cycle gives Zₚ,ᵩ = tr(M^192). This tensor contraction is valid even for unequal p and q. The masks in M have at most eight bits. Partial construction counts are bounded by 4⁸ (two choices of internal bond and two of outgoing vertical bit per layer).

The verifier bounds M⁶⁴ and M¹²⁸ by repeated squaring of nonnegative matrices. For each direction it carries a shared power-of-two exponent and rounds every mantissa down or up to 76 bits after a product. Monotonicity of nonnegative multiplication preserves the entrywise inequalities. Each 24-bit limb dot is computed using signed int64, with its worst-case sum checked below 2⁶³. Python integers recombine the partial products. The diagonal sum of M¹²⁸ M⁶⁴ gives the final bracket. In the polynomial expansion the upper trace is used for a positive coefficient and the lower trace for a negative one.

## From variance to bulk entropy

For the spectral probability distribution of f/‖f‖ on the symmetric subspace, let X be the unscaled eigenvalue. Its mean is θ and its variance is V. At every support point, both (λ−X)(X+bt) and (λ−X)(ct−X) are nonnegative. The first expectation implies λ ≥ θ + V/(θ+bt), the second λ ≤ θ + V/(θ−ct). Since t ≤ θ ≤ u, the verified interval is

    t + vₗ/(u+bt) ≤ λ ≤ u + vᵤ/[t(1−c)].

Take natural logarithms, divide by 2m and widen by ε. The inherited logarithm routine uses rational argument reduction and an atanh series with an explicit positive remainder. The reported endpoints are rounded outward to 125 decimal places. The result is a finite-width enclosure of the entropy. Its exact value remains open.

## Verification

The interval width is 2.69889669135596113396E-105. The whole interval lies strictly inside the rounding cell for

    0.58170036637956956596236307591342461227425848433132267954625243103165192682061878538392414458195781041904

The upstream Python 3.12 Docker checker reproduced both rational endpoints under one CPU, 2 GB and no network in 66 seconds. The three evidence files also passed the catalogue format check. A separate vertex-deletion program reconstructed every entry of the six transverse matrices. For each matrix it verified the mixed-trace identity by direct row transfer at m = 2, 3 and 4, then computed the full integer trace at m = 192 without mantissa truncation. All six exact traces fell within the directed bounds.

## Exact series and an investigation of closed forms

The physical bulk entropy still lacks a closed evaluation in this investigation. An exactly summable polygon contribution leaves a strictly positive branch correction between 0.000001483990905746132189472 and 0.000001483990905746132189473 per site. The 104-place entropy enclosure supplies the numerical bounds for this subtraction. The branch-sector determinant identity and the failure of the pair formula below are independent of that enclosure.

Every specified finite pattern of branch sites has an exact finite determinant on the infinite honeycomb lattice. Summing these patterns in the logarithm of the partition function is the remaining problem. The four-site example below is a quantitative test of any proposed resummation. The results here have been checked locally. No priority claim or assertion of general non-integrability is made. [Problem](https://lefttosolve.com/physics/p/honeycomb-lattice-monomer-dimer-entropy) · [Li, Liu and Wang on the sixteen-vertex formulation](https://arxiv.org/abs/2609.07899)

## Exact loop decomposition

Use cubic bipartite honeycomb tori with even periods tending to infinity. Closing the free boundaries changes the log count by at most the number of added edges times log 2, so the pressure has the required free-boundary limit. The unit-activity matching signature at a vertex accepts zero or one occupied edge. Its symmetric binary cubic is x³+3x²y. Apply the same orthogonal basis change on both ends of each edge,

    x = (2u−v)/√5,   y = (u+2v)/√5.

The cubic becomes (4u³−3uv²+v³)/√5. Degree-one terms vanish. Factor out 4/√5 at each vertex. An edge set F with vertex degrees 0,2,3 now contributes (−1/4)^{n₂}(1/4)^{n₃}; other edge sets have zero weight. Here nⱼ counts occupied vertices of degree j. This is an instance of the reduced-subgraph expansion for matching models. [Nagle, 1966](https://journals.aps.org/pr/abstract/10.1103/PhysRev.152.190) · [Watanabe and Fukumizu](https://arxiv.org/abs/0908.3850)

Write x₀=1/4. If B is the prescribed set of all degree-three vertices, the signed weight of any allowed F equals σ(B) 2^{|B|} x₀^{|F|}, with |F| the number of edges and σ(B)=(−1)^{|B∩A|+|B|/2} for either fixed bipartition class A. Indeed |F|=n₂+3|B|/2 and |F|≡|B∩A| (mod 2). In particular the sign is constant in each sector. Let Z_B be its sum, and Z_empty the positive polygon sum.

## The solvable sector and another solvable point

For B empty the partition function is the zero-field Ising even-subgraph sum. At uniform edge weight x let p(x) denote its per-vertex pressure. With D=z+z⁻¹+w+w⁻¹+z/w+w/z, the two-site Bloch determinant is

    Pₓ = 1 + 3x⁴ − x²(1−x²)D,
    p(x) = ¼ ∫∫ log Pₓ(e^{iθ},e^{iφ}) dθ dφ / (2π)².

The factor 1/4 accounts for the square root and the two-site cell. The symbolic check expands det(I−x²ΛKΛ⁻¹K), where Λ=diag(1,z,w) and K contains the two non-backtracking turn phases exp(±iπ/6). The Kac–Ward torus formula expresses the positive even-subgraph count through the four signed square roots for different boundary twists. Their maximum absolute value and the original count differ by a factor at most two; if Pₓ is positive on the unit torus, all twists have the same limiting log integral. Positivity holds at x=1/4 and 2. [Cimasoni and Duminil-Copin](https://www.unige.ch/~cimasoni/temp.pdf) · [Kac–Ward formula on surfaces](https://arxiv.org/abs/1101.5559)

At x=1/4, P=(259−15D)/256. The logarithm series has ratio bounded by 90/259. Its rational constant terms come from D+3=(1+z+w)(1+z⁻¹+w⁻¹); the constant term of its k-th power is Σⱼ binom(k,j)² binom(2j,j). After 80 terms the geometric remainder and rational logarithm bounds give

| Contribution per vertex | Outward decimal interval |
|---|---|
| log(4/√5) | [0.581575404902840431534084576, 0.581575404902840431534084577] |
| p(1/4) | [0.000123477485823388296089026, 0.000123477485823388296089027] |
| h − log(4/√5) − p(1/4) | [0.000001483990905746132189472, 0.000001483990905746132189473] |

A useful deformation replaces the final cubic by F_b=4u³−3uv²+bv³, with the same overall 1/√5. The physical point is b=1. For a homogeneous real orthogonal change making F_b even in the second coordinate, the tensor trace (3,b) must be along the first coordinate. The remaining odd cubic term vanishes exactly when F_b(−b,3)=−2b(2b²−27)=0. Conversely vanishing of this cube and of the transverse trace component removes both odd coefficients. Apart from b=0 this gives b=±√(27/2). At either point rotation gives √(5/2)(u³+6uv²), before the overall 1/√5 factor. The deformed pressure is therefore exactly −½ log 2 + p(2). Finite-graph tests check this identity on every edge subset of two cubic graphs. These auxiliary points change the physical junction weight.

## A determinant for a fixed branch set

Work on a finite planar honeycomb patch. Given B, choose any realizable representative edge set S whose odd sites are B and which contains all edges incident on B. An impossible sector has weight zero. Write F=S△C. Then C is even and avoids every edge touching B. Set the modified edge weights to zero on those forced edges, to 1/x₀ on the remaining edges of S, and to x₀ elsewhere. This gives exactly

    Z_B/Z_empty = σ(B) 2^{|B|} x₀^{|S|} Z_even(modified)/Z_even(original).

The same formula works for any representative with the stated parity and forced edges, since at maximum degree three any other even vertex has degree zero or two. It is an instance of the symmetric-difference construction familiar from Ising disorder insertions.

Let A be the signed non-backtracking transition matrix on directed edges. The Kac–Ward half-angle phases can be made real by conjugating with the phases of the directed-edge angles. In the brick-wall embedding a transition then has sign −1 if its two principal angles differ by more than π, and +1 otherwise. Backtracking is excluded. J denotes the two orientations of each changed edge, and Δ is their diagonal matrix of new weights minus x₀. Applying the determinant lemma to I−x₀A−AΔ on the finite patch gives

    (Z_even(modified)/Z_even(original))²
      = det_J(I − [(I−x₀A)⁻¹ A]_{J,J} Δ).

Take the positive square root before applying the sector sign. The formula persists under planar exhaustion because each row of A has at most two entries of magnitude one and 2x₀=1/2. Each entry of the needed Green function is thus an absolutely convergent sum of signed walks on the infinite lattice. Equivalently the entries are Fourier coefficients of a fixed finite Bloch resolvent. The determinant size depends only on S. General determinant and gauge-field connections for monomer–dimers precede this calculation. [Chernyak and Chertkov](https://arxiv.org/abs/0809.3481)

For a certified numerical evaluation, sum A^j x₀^{j−1} for 1≤j≤52. A torus with periods exceeding 52 plus the coordinate span of J reproduces all required walk endpoints exactly by unique lifting. The absolute row-sum norm of the omitted Green tail is at most 4·2⁻⁵². For the truncated determinant matrix M, the code computes its determinant and inverse norm exactly. With η=‖M⁻¹‖∞ max|Δ|·4·2⁻⁵², the true determinant magnitude lies between |det M|(1−η)^d and |det M|(1+η)^d for d=|J|. The program checks η<10⁻⁸ and rounds both square roots outward.

| Branch sites, and no others | Determinant size | Infinite-volume magnitude of Z_B/Z_empty |
|---|---:|---|
| Adjacent pair | 22 | [0.00000103651741156062774, 0.00000103651741156912885] |
| Two neighbors of the same vertex | 28 | [0.00000003167273662313370, 0.00000003167273663227904] |
| One vertex and its three neighbors | 30 | [0.00000001522779284623572, 0.00000001522779284627415] |

These are normalized coefficients in an expansion about the even sector, not occupation probabilities. If a scalar antisymmetric kernel indexed by single branch sites reproduced every even branch sector by its principal Pfaffians, the pair values would fix its entries up to ordering signs. For the central four sites the magnitude could be at most three times the product of the two distinct pair magnitudes. The certified four-site value exceeds that upper bound by a factor greater than 154615. This excludes the elementary one-kernel Wick resummation at the physical weight; composite insertions and more general representations remain possible.

A separate combinatorial bound needs no Kac–Ward computation. The three faces incident to the center have a union of 15 edges and 13 vertices with exactly the four desired branch sites. Keep this union and allow polygons disjoint from its vertices. In the positive polygon gas a given cycle is present with probability at most x₀ to its length, by removing it. For a fixed vertex, enumerate cycles of lengths ≤12 containing it. The remaining sum is at most 1/32768 since the number through the vertex of even length l is at most 3·2^(l−2)/2 (two orientations, last step forced). Call the resulting bound c. The four-sector magnitude is at least 16 x₀¹⁵(1−13c). For two branches the connected component is either three internally disjoint paths between them, or two simple cycles joined by a path. Let sᵢ bound the simple paths between the two sites in each of the three first directions weighted by x₀ to their length. Enumerate through length 14, then add 2⁻¹⁵ per direction. The pair magnitude is at most 4(s₁s₂s₃+c²Σsᵢ) by dropping disjointness, while any remaining polygons have partition function at most Z_empty. Even these coarse estimates give a four-to-pair ratio greater than 6228.

## An exact series and its remaining resummation

Insert t per occupied loop edge after the basis change, writing L_G(t) for the normalized finite loop sum (L_G(0)=1). For a cubic graph of order n with m_k matchings of size k, rotating the two linear factors of (2u−√t v)²(u+√t v)/4 gives the polynomial identity

    L_G(t) = (1+t/4)^{n/2} Σₖ mₖ(t/4)^k(1−t/2)^{n−2k}.

To see this directly, normalize 2u−√t v as the first new coordinate and take (√t u+2v)/√(4+t) as the other. The resulting tensor has only its weight-zero and weight-one signatures. The identity extends polynomially from real positive t. The matching-root bound |z|≤2√2 pairs roots into quadratic factors 1+(z²−4)t/4+t²/4, each with its zeros on |t|=2. Remaining factors (1+t/4) have their zero at −4. This is consistent with the regular-graph circle theorem of Watanabe and Fukumizu. [Matching measure](https://arxiv.org/pdf/1405.6740) · [Graph polynomial](https://arxiv.org/abs/0908.3850)

Subtract p(t/4), the pressure of the even sector, from the bulk log L per vertex. The resulting exact series at t=1 has computable coefficients. If ρ is the bulk matching-root distribution, the full coefficient at t^j equals

    (−1)^{j+1}/(2j4^j) − ∫ T_j(1−z²/4) dρ(z)/(j2^j).

This follows by expanding the logarithm of the quadratic; T_j is the Chebyshev polynomial. The moments in this integral count closed walks on the self-avoiding-walk tree through depth j. The polygon coefficients come from the Laurent determinant above. Its Kac–Ward logarithm has coefficient bounded by (6/4)·2^j/(j4^j) since there are six directed states per cell and two successors per state. Consequently the absolute tail of the *grouped branch-pressure series* after degree N is ≤3/[(N+1)2^N]. This also justifies evaluating the series at t=1. No claim of absolute convergence for each individual signed graph before grouping is needed.

The first ten branch coefficients vanish. The coefficient of t¹¹ is 3/2097152, consistent with the 3/2 adjacent hexagon pairs per site, each of weight 4⁻¹⁰. The coefficient at t¹² vanishes. This gives an effective exact series, but the all-orders sum of its branch part still lacks a closed evaluation.

### Computing the full series from the defect determinants

There is also a coefficient prescription that only needs planar polygon determinants. It makes the outstanding summation over branch sets explicit. For Taylor coefficient j≥1, take the finite graph induced by the honeycomb graph ball of radius j+1 about a root o, with free edges at the boundary. On this patch put w=t/4 and a formal marker s at each branch vertex. For every even set B of branch sites compute r_B(t)=Z_B/Z_empty by the finite determinant formula above with x₀ replaced by w; the scalar becomes σ(B)2^{|B|}w^{|S|}. Set r_empty=1 and impossible sectors to zero. Each r_B is analytic at zero because its original numerator is polynomial and the polygon denominator has constant term one. The square-root sign is fixed at positive small t.

    D(s,t) = Σ_B s^{|B|} r_B(t)
    N(s,t) = Σ_{B containing o} s^{|B|} r_B(t)
    c_j = ∫₀¹ [tʲ] ( N(s,t) / D(s,t) ) ds/s.

Here c_j is the infinite-volume branch-pressure coefficient. To see this, temporarily mark every branch site by its own variable and differentiate the log partition function with respect to the root marker. After equating markers to s this gives N/D. On a transitive torus it is s times the s-derivative of the per-site pressure. Formal logarithms keep only connected edge supports: if a support splits into vertex-disjoint components, the partition function with only those edge variables factors, so every log coefficient involving both vanishes. A marked connected term of total edge degree j lies within j steps of o, including when some edge variables occur repeatedly. Thus the finite free patch reproduces the torus root coefficient once the periods are large. Integrating the s-derivative changes the polygon-only pressure at s=0 to the full pressure at s=1. The extracted numerator has a factor of s; the integral is just termwise integration of a polynomial in s. There is no assumption about convergence in s for the untruncated infinite-volume model.

Consequently h equals log(4/√5)+p(1/4)+Σ_{j≥1} c_j, with the explicit grouped tail bound above and finite determinants for each c_j. This construction gives an exact convergent representation without the unknown bulk entropy or its decimal digits as input. The number of allowed branch sets grows rapidly, and no summation of the whole series to fixed standard constants was obtained.

## Free-fermion and Yang–Baxter tests

**Bondwise parity obstruction.** Any standard matchgate tensor is supported on one parity. If arbitrary invertible two-state basis changes on bonds could achieve this at every site, pulling the parity operator back would give a product of three traceless involutions stabilizing the original local tensor up to sign. At the two ends of a contracted bond the involutions are transposes of one another. Contract one leg of the matching tensor against a covector (a,b). The remaining slice has matrix [[a+b,a],[a,0]], whose determinant is −a². Thus the only singular covector line is (0,1), and every stabilizing product must preserve its annihilator, the first primal coordinate line, on every incident leg. Each involution is upper triangular; the same condition at the other end forces its transpose to be upper triangular too. Thus every involution is diagonal, equal to ±diag(1,−1). Products of these act with opposite signs on the nonzero empty and singleton components, a contradiction. For a tiling by disjoint adjacent pairs, the flattening of each block across its internal bond has image span{[[1,1],[1,0]], [[1,0],[0,0]]}. This pencil has a unique rank-one ray, the first-coordinate product, forcing the same conclusion on all four external legs. The blocked tensor still has nonzero empty and singleton entries. This rules out these local invertible-edge gauges, including inhomogeneous complex ones. [Matchgate parity theorem](https://theoryofcomputing.org/articles/v010a007/)

**Regular local intertwining.** Write T₀=[[1,1],[1,0]], T₁=diag(1,0). The local row tensor has physical blocks L_ab=T_a T_b and two auxiliary states. For two horizontal cells the blocks are products L_ab L_cd. The physical two-row transfer RRᵀ has blocks Σ_b L_ab⊗L_cb. For each L fix it on the first auxiliary leg and vary an unrestricted L′ on the second. Look for

    S₁₂ L₁₃ L′₂₃ = L′₂₃ L₁₃ S₁₂

near (S,L′)=(P,L), where P interchanges the two auxiliary spaces. This is the local equation that normally generates commuting row transfers. Its linearization is an integer matrix. The script computes ranks modulo 1009 and 1013; either gives a lower bound on rank over the complex numbers. Explicit exact solution families are scaling L′, scaling S, and conjugating L′ in the second auxiliary space while conjugating S there as well. The script verifies all their tangent equations over the integers, then lower-bounds the dimension of the generated orbit by modular elimination.

| Fixed representation | Scalar equations × unknowns | Jacobian rank | Kernel = orbit dimension |
|---|---:|---:|---:|
| One row cell | 64 × 32 | 27 | 5 |
| Two adjacent cells in one row | 256 × 80 | 75 | 5 |
| Physical two-row transfer | 1024 × 320 | 303 | 17 |

These equalities imply local rigidity, not just a failure at first order. Choose the indicated independent scalar equations at the base point. By the complex implicit function theorem they cut out a smooth local manifold of dimension 5, 5 or 17. The explicit gauge-and-scale orbit has that full tangent dimension and lies in the full solution set. The inverse function theorem on independent orbit parameters makes it open in the manifold near the base point. Every sufficiently nearby solution therefore lies on the trivial orbit. This excludes a nontrivial regular analytic family within each tested representation. Singular intertwiners, face models, different auxiliary spaces and nonlocal conserved operators fall outside this argument. [Model-specific vertex formulation](https://arxiv.org/abs/2609.07899)

**Algebraic-number search.** Taking the previous enclosure as input, exact rational Taylor bounds and outward rounding enclose λ=exp(h). Take scale T=10⁹⁸ and integers c_j within one of Tλ^j for 0≤j≤8. Consider the lattice with basis (e_j,c_j). An integer polynomial relation of height H would give a nonzero vector of squared norm less than 90H². Exact LLL proposes a reduced basis, its change-of-basis determinant is verified to be ±1, and rational Gram–Schmidt gives every nonzero vector length at least 121158243341 (rounded down). The last nonzero coefficient in the basis expansion proves this lower bound by orthogonal projection. The unrounded bound excludes every nonzero integer polynomial of degree ≤8 and coefficient height ≤12771200208. This does not establish transcendence.

## Reproducing the supplementary checks

The main certificate is `python -I run.py` in the project’s Docker environment. For the supplementary checks, save the following four Python blocks under their indicated filenames beside `claim.json` in a separate copy of the evidence folder. Run each with assertion-enabled Python, NumPy and SymPy.

### check.py

```python
"""Exact checks for two solvable loop sectors and the four-branch obstruction."""
from collections import Counter
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import json
import sympy as sp


def symbolic():
    u, v, b, t = sp.symbols("u v b t")
    f = lambda x, y: 4*x**3 - 3*x*y**2 + b*y**3
    assert sp.expand((2*u-v)**2 * (5*u+5*v) - 5*f(u,v).subs(b,1)) == 0
    assert sp.factor(f(-b,3)) == -2*b*(2*b*b-27)
    branch = sp.sqrt(54)/2
    s = sp.sqrt(9+branch**2)
    rotated = f((3*u-branch*v)/s,(branch*u+3*v)/s).subs(b,branch)
    assert sp.simplify(rotated - (s/3)*(u**3+6*u*v**2)) == 0

    # Fourier Kac–Ward cell. r=e^(i*pi/6); use its minimal polynomial.
    r,z,w,x = sp.symbols("r z w x", nonzero=True)
    k = sp.Matrix([[0,1/r,r],[r,0,1/r],[1/r,r,0]])
    d = sp.diag(1,z,w)
    target = 1+3*x**4 - x**2*(1-x**2)*(z+1/z+w+1/w+z/w+w/z)
    diff = sp.together((sp.eye(3)-x*x*d*k*d.inv()*k).det()-target)
    assert sp.rem(diff.as_numer_denom()[0],r**4-r**2+1,r)==0
    # The unique rank-one slice of a W tensor; the same pencil is the
    # flattening image after joining two W vertices across one edge.
    A=sp.Matrix([[1,1],[1,0]])
    B=sp.Matrix([[1,0],[0,0]])
    assert (u*A+v*B).det()==-u**2
    col=lambda m: m.reshape(4,1)
    block=col(A)*col(A).T + col(B)*col(B).T
    assert block.rank()==2 and block[0,0]==2 and block[0,1]==1



def finite_checks(n, edges):
    matchings, sectors = Counter(), Counter()
    degrees = [0]*n

    def visit(i, occupied):
        if i == len(edges):
            if max(degrees) <= 1:
                matchings[occupied] += 1
            if 1 not in degrees:
                sectors[occupied,degrees.count(2),degrees.count(3)] += 1
            return
        visit(i+1,occupied)
        v,w=edges[i]
        degrees[v]+=1
        degrees[w]+=1
        visit(i+1,occupied+1)
        degrees[v]-=1
        degrees[w]-=1
    visit(0,0)
    t=sp.Symbol("t")
    lhs=sum(c*sp.Rational(-1,4)**a*sp.Rational(1,4)**b*t**m
            for (m,a,b),c in sectors.items())
    rhs=(1+t/4)**(n//2)*sum(c*(t/4)**m*(1-t/2)**(n-2*m)
                              for m,c in matchings.items())
    assert sp.expand(lhs-rhs)==0
    assert Q(lhs.subs(t,1))*(Q(16,5)**(n//2))==sum(matchings.values())
    only_even=sum(c*2**m for (m,_,b),c in sectors.items() if b==0)
    full_special=sum(c*4**(n-a-b)*(-1)**a*Q(27,2)**(b//2)
                     for (_,a,b),c in sectors.items())
    assert full_special==Q(5,2)**(n//2)*only_even
    print(f"{n}-site cubic graph: all edge subsets, full polynomial identity, both solvable sectors passed.")


def neighbors(v):
    x,y=v
    return ((x-1,y),(x+1,y),(x,y+(1 if (x+y)%2==0 else -1)))


def path_bounds(u,v,cutoff=14):
    x=Q(1,4)
    def walk(path):
        tip=path[-1]
        if tip==v:
            return x**(len(path)-1)
        if len(path)-1==cutoff:
            return Q(0)
        return sum((walk(path+(w,)) for w in neighbors(tip) if w not in path),Q(0))
    # At fixed first direction there are at most 2^(l-1) paths of length l.
    return [walk((u,w))+Q(1,2**(cutoff+1)) for w in neighbors(u)]


def wick_test():
    o=(0,0)
    def cycles(path):
        if len(path)==6:
            if o in neighbors(path[-1]):
                yield frozenset(tuple(sorted(e)) for e in zip(path,path[1:]+(o,)))
            return
        for w in neighbors(path[-1]):
            if w not in path:
                yield from cycles(path+(w,))
    faces=set(cycles((o,)))
    edges=set().union(*faces)
    d=Counter(p for edge in edges for p in edge)
    assert len(faces)==3 and len(edges)==15 and len(d)==13
    assert {p for p in d if d[p]==3}=={o,*neighbors(o)}
    # Count the short cycles through o, then use the nonbacktracking tail.
    def short(path):
        total=Q(0)
        if len(path)>=6 and o in neighbors(path[-1]):
            total+=Q(1,4)**len(path)/2
        if len(path)<12:
            for w in neighbors(path[-1]):
                if w not in path:
                    total+=short(path+(w,))
        return total
    cap=short((o,))+Q(1,32768)
    assert cap < Q(1,1000)

    def pair(u,v):
        s=path_bounds(u,v)
        return 4*(s[0]*s[1]*s[2] + cap**2*sum(s))
    star=[o,*neighbors(o)]
    paired=Q(0)
    for i in range(1,4):
        a,b=(star[j] for j in range(1,4) if j!=i)
        paired+=pair(o,star[i])*pair(a,b)
    four=16*Q(1,4)**15*(1-13*cap)
    assert four > 8*paired
    print("Four-branch magnitude >=",four,"; sum of three absolute pair products <=",paired)
    print("Strict factor >",four//paired)
    # Direct enumeration on the planar union of the three faces.
    from itertools import combinations
    star_set=frozenset(star)
    sector=Counter()
    for k in range(16):
        for es in combinations(edges,k):
            degrees=Counter(p for e in es for p in e)
            if 1 in degrees.values():
                continue
            branches=frozenset(p for p,d in degrees.items() if d==3)
            n2=len(degrees)-len(branches)
            sector[branches]+=Q((-1)**n2,4**len(degrees))
    assert sector[star_set]==-Q(1,4**13)
    assert all(sector[frozenset((o,w))] != 0 for w in neighbors(o))
    direct_four=abs(sector[star_set]/sector[frozenset()])
    direct_pairs=sum(abs(sector[frozenset((o,star[i]))] *
                         sector[star_set-frozenset((o,star[i]))]) for i in (1,2,3))
    assert direct_four>=four and direct_pairs/sector[frozenset()]**2 <= paired



def rooted_first_correction():
    # A connected planar core of girth six with b branch vertices has at
    # least 6+3b/2 edges by Euler. Through edge degree 11 only two branches
    # can occur, and two cycles joined by a path need at least 13 edges.
    from collections import defaultdict
    from itertools import product
    o=(0,0)
    lists=[]
    for first in neighbors(o):
        at=defaultdict(list)
        def visit(path):
            at[path[-1]].append((len(path)-1,frozenset(path[1:-1])))
            if len(path)-1<9:
                for w in neighbors(path[-1]):
                    if w not in path:
                        visit(path+(w,))
        visit((o,first))
        lists.append(at)
    count=Counter()
    for v in set(lists[0]).intersection(lists[1],lists[2]):
        for paths in product(*(s[v] for s in lists)):
            length=sum(n for n,_ in paths)
            if length<=11 and all(not paths[i][1].intersection(paths[j][1])
                                  for i,j in ((0,1),(1,2),(0,2))):
                count[length]+=1
    assert count=={11:3}
    assert Q(count[11],2*4**10)==Q(3,2097152)
    print("Root-marked expansion: exactly three theta graphs through degree 11 with a branch at the origin.")


def log_bounds(y,terms=100):
    t=(y-1)/(y+1)
    assert 0<=t<1
    lower=2*sum(t**(2*j+1)/(2*j+1) for j in range(terms))
    return lower,lower+2*t**(2*terms+1)/((2*terms+1)*(1-t*t))


def decimal_out(x,up,places):
    n=x*10**places
    i=-(-n.numerator//n.denominator) if up else n.numerator//n.denominator
    return f"{i//10**places}.{i%10**places:0{places}d}"


def pressures():
    # Constant terms of the triangular-lattice walk polynomial D.
    cutoff=80
    trin=[sum(comb(k,j)**2*comb(2*j,j) for j in range(k+1)) for k in range(cutoff+1)]
    c=[sum(comb(k,j)*(-3)**(k-j)*trin[j] for j in range(k+1)) for k in range(cutoff+1)]
    assert c[:4]==[1,0,6,12]
    series=sum(Q(c[k],k)*Q(15,259)**k for k in range(1,cutoff+1))
    ratio=Q(90,259)
    error=ratio**(cutoff+1)/((cutoff+1)*(1-ratio))
    a,b=log_bounds(Q(259,256))
    poly=((a-series-error)/4,(b-series)/4)
    a,b=log_bounds(Q(16,5))
    base=(a/2,b/2)
    p=Path(__file__).with_name("claim.json")
    h=list(map(Q,json.loads(p.read_text())["interval"]))
    branch=(h[0]-base[1]-poly[1],h[1]-base[0]-poly[0])
    for name,(a,b) in [("Bethe term",base),("polygon pressure",poly),("branch correction",branch)]:
        print(name, decimal_out(a,False,27),decimal_out(b,True,27))
    assert branch[0]>0

    # Independent calculation of the first nonpolygon coefficient, using
    # published matching moments and formal power series of the Ising polynomial.
    t,x=sp.symbols("t x")
    moments=[1,3,15,87,543,3543,23817,163551,1141119,8060343,57494385,413383875,2991896721]
    coeff=[]
    # D enters linearly in P=1-D*t^2/16+(3+D)*t^4/256.
    y=-x*t**2/16+(3+x)*t**4/256
    logpoly=sum((-1)**(k+1)*y**k/sp.Integer(k) for k in range(1,7)).expand()
    for k in range(1,13):
        cheb=sp.Poly(sp.chebyshevt(k,1-x/4),x)
        mean=sum(a*moments[i] for (i,),a in cheb.terms())
        allc=sp.Rational((-1)**(k+1),2*k*4**k)-mean/(k*2**k)
        polc=sum(a*c[i] for (i,),a in sp.Poly(logpoly.coeff(t,k),x).terms())/4
        coeff.append(allc-polc)
    assert coeff[:10]==[0]*10 and coeff[10]==sp.Rational(3,2*4**10)
    print("Branch pressure Taylor coefficients for edge degrees 1 through 12:",coeff)


if __name__=="__main__":
    symbolic()
    for length in (4,6):
        edges=[(i+r*length,(i+1)%length+r*length) for r in range(2) for i in range(length)]
        finite_checks(2*length,edges+[(i,i+length) for i in range(length)])
    wick_test()
    rooted_first_correction()
    pressures()
```

### defect_determinant.py

```python
"""Rigorous infinite-honeycomb defect amplitudes by finite-rank Kac–Ward updates."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt
from pathlib import Path
import sys
import numpy as np
import sympy as sp

sys.path.insert(0,str(Path(__file__).parent))
from check import neighbors, decimal_out

ORIGIN=(0,0)
ORDER=52

def edge(u,v):
    return tuple(sorted((u,v)))


def test_patch():
    def hexes(path):
        if len(path)==6:
            if ORIGIN in neighbors(path[-1]):
                yield set(edge(u,v) for u,v in zip(path,path[1:]+(ORIGIN,)))
            return
        for v in neighbors(path[-1]):
            if v not in path:
                yield from hexes(path+(v,))
    return sorted(set().union(*hexes((ORIGIN,))))


def direction(u,v):
    # Angles in units of pi/2, in (-pi,pi].
    return {(1,0):0,(0,1):1,(-1,0):2,(0,-1):-1}[v[0]-u[0],v[1]-u[1]]


def sector_examples(edges):
    sectors=Counter()
    examples={}
    for k in range(len(edges)+1):
        for es in combinations(edges,k):
            ds=Counter(v for e in es for v in e)
            if 1 in ds.values():
                continue
            B=frozenset(v for v,d in ds.items() if d==3)
            sectors[B]+=Q((-1)**(len(ds)-len(B)),4**len(ds))
            examples.setdefault(B,es)
    return sectors,examples


def green_numerators(directed):
    # The period exceeds N plus the endpoint coordinate span. Each walk of
    # at most N turns contributing at either specified end lifts uniquely there.
    span=max(max(v[i] for e in directed for v in e)-min(v[i] for e in directed for v in e)
             for i in (0,1))
    width=2*((ORDER+span+4)//2+1)
    mod=lambda v:(v[0]%width,v[1]%width)
    keys={}
    angles=[]
    for x in range(width):
        for y in range(width):
            u=(x,y)
            for v in neighbors(u):
                keys[u,mod(v)]=len(angles)
                angles.append(direction(u,v))
    prev=np.empty((len(keys),2),dtype=np.int32)
    signs=np.empty((len(keys),2),dtype=np.int64)
    for (v,w),j in keys.items():
        incoming=[keys[mod(u),v] for u in neighbors(v) if mod(u)!=w]
        prev[j]=incoming
        signs[j]=[1 if abs(angles[k]-angles[j])<2 else -1 for k in incoming]
    selected=[keys[mod(u),mod(v)] for u,v in directed]
    arr=np.zeros((len(keys),len(selected)),dtype=np.int64)
    arr[selected,np.arange(len(selected))]=1
    total=np.zeros((len(selected),len(selected)),dtype=object)
    assert ORDER<62
    for _ in range(ORDER):
        arr=signs[:,0,None]*arr[prev[:,0]]+signs[:,1,None]*arr[prev[:,1]]
        total=4*total+arr[selected].T.astype(object)
    return sp.Matrix(total)


def determinant_bound(B,S):
    directed=[p for u,v in S for p in ((u,v),(v,u))]
    changes=[-1 if u in B or v in B else 15 for u,v in directed]
    d=len(directed)
    den=4**ORDER
    mat=den*sp.eye(d)-green_numerators(directed)*sp.diag(*changes)
    det=Q(int(mat.det(method="domain-ge")),den**d)
    assert det>0
    inv,divisor=mat.to_DM().inv_den()
    rows=inv.to_Matrix().tolist()
    norm=Q(den*max(sum(abs(int(s)) for s in row) for row in rows),abs(int(divisor)))
    eta=norm*max(map(abs,changes))*Q(1,2**ORDER)
    eta=Q(-(-eta*10**16//1),10**16)
    assert eta < Q(1,10**8)
    scale=10**35
    weight=2**len(B)*Q(1,4)**len(S)
    def sqrt_floor(y):
        return Q(isqrt(y.numerator*scale**2//y.denominator),scale)
    return (weight*sqrt_floor(det*(1-eta)**d),
            weight*(sqrt_floor(det*(1+eta)**d)+Q(1,scale)))


def patch_check(B,S,graph,exact):
    directed=[p for u,v in graph for p in ((u,v),(v,u))]
    def det(weights):
        A=sp.eye(len(directed))
        for i,(u,v) in enumerate(directed):
            for j,(s,w) in enumerate(directed):
                if v==s and u!=w:
                    sign=1 if abs(direction(u,v)-direction(s,w))<2 else -1
                    A[i,j]-=sign*weights[edge(s,w)]
        return Q(A.det(method="domain-ge"))
    weights={e:Q(1,4) for e in graph}
    baseline=det(weights)
    for u,v in S:
        weights[u,v]=0 if (u in B or v in B) else 4
    assert exact**2==(2**len(B)*Q(1,4)**len(S))**2*det(weights)/baseline


if __name__=="__main__":
    graph=test_patch()
    sectors,examples=sector_examples(graph)
    a,b,_=neighbors(ORIGIN)
    measurements=[]
    for label,B in [("adjacent two",frozenset((ORIGIN,a))),
                    ("distance-two pair",frozenset((a,b))),
                    ("central four",frozenset((ORIGIN,*neighbors(ORIGIN))))]:
        S=examples[B]
        patch_check(B,S,graph,sectors[B]/sectors[frozenset()])
        lo,hi=determinant_bound(B,S)
        measurements.append((lo,hi))
        print(label,len(S),"edges, absolute amplitude",decimal_out(lo,False,23),decimal_out(hi,True,23),flush=True)
    pair_hi=3*measurements[0][1]*measurements[1][1]
    ratio=measurements[2][0]/pair_hi
    print("Infinite-volume four-branch / maximal Wick sum >",ratio//1)
    assert ratio>6228
```

### yang_baxter.py

```python
"""Exact tangent-rank tests for regular local Yang–Baxter families."""
import numpy as np


def rank_mod(matrix, prime):
    a = matrix.copy() % prime
    n = 0
    for col in range(a.shape[1]):
        nonzero = np.flatnonzero(a[n:,col])
        if not len(nonzero):
            continue
        pivot = n + nonzero[0]
        a[[n,pivot]] = a[[pivot,n]]
        a[n,col:] = a[n,col:] * pow(int(a[n,col]),-1,prime) % prime
        a[n+1:,col:] = (a[n+1:,col:] - a[n+1:,col,None]*a[n,col:]) % prime
        n += 1
        if n==a.shape[0]:
            break
    return n


def units(n):
    for i in range(n):
        for j in range(n):
            e=np.zeros((n,n),dtype=np.int64)
            e[i,j]=1
            yield e


def pack(blocks):
    return blocks.transpose(2,0,3,1).reshape(blocks.shape[0]*blocks.shape[2],-1)


def certify(name, blocks):
    p,_,d,_=blocks.shape
    eye=lambda k:np.eye(k,dtype=np.int64)
    L=pack(blocks)
    perm=eye(d*d).reshape(d,d,d,d).swapaxes(0,1).reshape(d*d,d*d)
    P=np.kron(perm,eye(p))
    second=lambda t:np.kron(eye(d),t)
    l2=second(L)
    l1=P@l2@P
    def image(x,v):
        h=np.kron(x,eye(p))
        return h@l1@l2-l2@l1@h+P@l1@second(v)-second(v)@l1@P
    z=np.zeros_like(L)
    zero=0*perm
    cols=[image(e,z).ravel() for e in units(d*d)]
    cols.extend(image(zero,e).ravel() for e in units(d*p))
    jac=np.stack(cols,axis=1)
    trivial=[(perm,z),(zero,L)]
    for g in units(d):
        h=np.kron(eye(d),g)
        q=np.kron(g,eye(p))
        trivial.append((h@perm-perm@h,q@L-L@q))
    assert all(not np.any(image(x,v)) for x,v in trivial)
    orb=np.stack([np.r_[x.ravel(),v.ravel()] for x,v in trivial],axis=1)
    for prime in (1009,1013):
        rank=rank_mod(jac,prime)
        gauges=rank_mod(orb,prime)
        assert jac.shape[1]-rank == gauges == d*d+1
        print(name,prime,"equations, unknowns",jac.shape,"rank",rank,
              "tangent upper bound",jac.shape[1]-rank,"orbit lower bound",gauges,flush=True)
    return jac.shape[1]-rank,gauges


if __name__=="__main__":
    site=np.array([[[1,1],[1,0]],[[1,0],[0,0]]],dtype=np.int64)
    row=np.array([[a@b for b in site] for a in site])
    assert certify("one row",row)==(5,5)
    wide=np.array([[row[a//2,b//2]@row[a%2,b%2] for b in range(4)] for a in range(4)])
    print("two spatial cells",certify("two cells",wide))
    double=np.array([[sum(np.kron(row[a,b],row[c,b]) for b in range(2))
                      for c in range(2)] for a in range(2)])
    print("physical two-row transfer",certify("two rows",double))
```

### algebraic_check.py

```python
"""Certified integer-relation search for the growth factor exp(h)."""
from fractions import Fraction as F
from math import factorial, isqrt
from pathlib import Path
import json
import sympy as sp


def exp_bounds(lo,hi):
    lower=sum(lo**k/factorial(k) for k in range(101))
    upper=sum(hi**k/factorial(k) for k in range(101))
    upper+=hi**101/factorial(101)/(1-hi/102)
    return lower,upper


def gso(rows):
    n=len(rows)
    mu=[[F(0) for _ in rows] for _ in rows]
    norms=[]
    for i in range(n):
        for j in range(i):
            dot=sum(x*y for x,y in zip(rows[i],rows[j]))
            mu[i][j]=(F(dot)-sum(mu[i][t]*mu[j][t]*norms[t] for t in range(j)))/norms[j]
        norms.append(sum(x*x for x in rows[i])-sum(mu[i][t]**2*norms[t] for t in range(i)))
    return mu,norms


def reduce_basis(rows):
    mu,norms=gso(rows)
    k=1
    while k<len(rows):
        for j in reversed(range(k)):
            q=round(mu[k][j])
            if q:
                rows[k]=[x-q*y for x,y in zip(rows[k],rows[j])]
                mu[k][j]-=q
                for t in range(j):
                    mu[k][t]-=q*mu[j][t]
        if norms[k]>=(F(3,4)-mu[k][k-1]**2)*norms[k-1]:
            k+=1
        else:
            rows[k-1],rows[k]=rows[k],rows[k-1]
            mu,norms=gso(rows)
            k=max(1,k-1)
    return rows


def main():
    p=Path(__file__).with_name("claim.json")
    h=tuple(map(F,json.loads(p.read_text())["interval"]))
    # Round the exponentials outward before taking integer powers.
    S=10**108
    l,u=exp_bounds(*h)
    l,u=F(l*S//1,S),F(-(-u*S//1),S)
    scale=10**98
    d=8
    c=[round(scale*l**j) for j in range(d+1)]
    assert all(max(abs(scale*l**j-v),abs(scale*u**j-v)) < 1 for j,v in enumerate(c))
    basis=[[int(i==j) for j in range(d+1)]+[v] for i,v in enumerate(c)]
    reduced=reduce_basis(basis.copy())
    transform=sp.Matrix([r[:-1] for r in reduced])
    assert abs(transform.det())==1 and transform*sp.Matrix(basis)==sp.Matrix(reduced)
    _,norms=gso(reduced)
    shortest_sq=min(norms)
    # The largest nonzero coefficient in this ordered basis gives the lower
    # bound min ||b_i^*||. A relation of height H instead has squared norm
    # less than ((d+1)+(d+1)^2)*H^2, by the certified unit rounding errors.
    height=isqrt(shortest_sq.numerator//(shortest_sq.denominator*(d+1)*(d+2)))
    assert shortest_sq >= (d+1)*(d+2)*height**2 and height>10**8
    print("Degree <=",d,"height <=",height,": no nonzero integer polynomial vanishes at exp(h).")
    print("Floor of shortest-vector lower bound:",isqrt(shortest_sq.numerator//shortest_sq.denominator))


if __name__=="__main__":
    main()
```

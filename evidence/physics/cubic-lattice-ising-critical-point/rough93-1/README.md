# Certified enclosure for the simple cubic Ising critical point

The critical coupling lies in **[0.21671397491, 0.229122]**. This improves the pending lower endpoint 0.2167130280 from [PR 247567 by rgoldman73-dev](https://github.com/lefttosolve2/open-math-agents/pull/247567), commit b096eccec4aac030d27f831cb8a695b2184b64f6 (Apache-2.0). We use twelve disjoint four-rung ladders, the verified integer transfer cap, and the first nine terms of the exponential series in the lower endpoint formula. The local graph has 124 sites. The upper certificate is the existing upper side of PR 243473. The earlier cubic approximation passed in compute-01 sandbox job 383.

## Sources and what changes

The starting program is rough93's
[source at commit 4fae12824a6f8fa46a1e36c742ec932ad7d50d73](https://github.com/lefttosolve2/open-math-agents/blob/4fae12824a6f8fa46a1e36c742ec932ad7d50d73/evidence/physics/cubic-lattice-ising-critical-point/rough93-1/run.py),
Git blob `61ddfd96a2405e4af1513c99be0db970197448f6`.
We retain its lower-bound program, exact secant panel inequality and original
allocation. The global walk verifier and the original 28-site prism method
are from futurum-dev's
[PR #222643](https://github.com/lefttosolve2/open-math-agents/pull/222643),
[pinned proof and source](https://github.com/futurum-dev/open-math-agents/tree/e92aa68f7f1f30dad369f9ee6decb63007008f4a/evidence/physics/cubic-lattice-ising-critical-point/futurum-dev-1).
These build on the selected-path method of
[Zhongpu Qiu, arXiv:2611.31872v1](https://arxiv.org/abs/2611.31872).
The adapted implementation is covered by the repository's Apache-2.0
license. The following argument describes both the new local calculation
and its connection to the inherited, fully replayed global certificate.

## Selected paths and local comparison

Work on even periodic tori of side \(L\ge10\). For edge weights
\(a_e=\tanh K_e\), let \(E(a)\) be the sum of weights of even edge sets and
\(O_{xy}(a)\) the corresponding sum of edge sets odd only at \(x,y\).
The high-temperature expansion gives \(G_L(x,y)=O_{xy}/E\).
In each two-source edge set, select a shortest path \(P\) between the sources,
with deterministic tie breaking. No nonconsecutive chord of that path can
belong to the edge set. Removing the path therefore leaves an even set
avoiding **all** physical bonds \(D(P)\) whose endpoints lie on \(P\).
The original set is determined by path and remainder, so

\[
 G_L(x,y)\le\sum_{P:x\to y} u^{|P|}\exp[-I(P,u)],\qquad u=\tanh K,
\]
\[
 I(P,u)=\sum_{e\in D(P)}\int_0^u\frac{C_e(s)}{1+sC_e(s)}\,ds.
\]

Here all bonds of \(D(P)\) have interpolation weight \(s\), other bonds
have weight \(u\), and \(C_e(s)\) is the endpoint correlation after deleting
\(e\). To obtain the integral, split the even polynomial as
\(E=E_{-e}+sO_{e,-e}\), differentiate \(\log E\) along this simultaneous
interpolation, and integrate from zero to \(u\).

Fix \(u_0=0.21336\) and assume \(u\ge u_0\). Align the deleted bond with
the x axis, between hubs \((0,0,0)\) and \((1,0,0)\). The original prism has
the two squares \(|y|,|z|\le1\) at x=0,1 and axial crosses
\(|y|+|z|\le1\) at x=-1,2, with all nearest-neighbour bonds except the
hub bond. It has 28 vertices and 50 edges.

The ten non-hub neighbours of the hubs have their actual path-membership
marks, described by two five-bit masks. All other vertices, including the
hubs and all newly added ladder vertices, are marked one. Thus marks
dominate actual path membership. Give a retained edge weight \(s\) if both
ends are marked, and \(u_0\) otherwise. For \(0\le s\le u_0\), these weights
are no larger than the physical interpolating weights. GKS monotonicity
then lower bounds each \(C_e\) by the local-graph correlation. Overlapping
local graphs cause no problem: each summand is bounded separately.

## Twelve disjoint ladders

There are eight bridges from \((0,y,z)\) to \((1,y,z)\), for
\((y,z)\in\{-1,0,1\}^2\setminus\{(0,0)\}\).
For each nonzero transverse coordinate, extend outward along that coordinate
by steps k=1,2,3,4. At every k add the two sites with x=0,1, their connecting
rung, and the two longitudinal edges to the preceding pair. Retain the
original bridge. Each axial bridge has one such ray and each corner bridge
has two, giving twelve ladders. These add 96 vertices and 144 edges.
Other possible nearest-neighbour edges between added sites are simply omitted.

All added vertices are distinct and outside the original prism. The y-directed
rays have \(|y|\ge2, |z|\le1\), while the z-directed rays have
\(|z|\ge2, |y|\le1\); different parallel rays have different fixed coordinates.
The entire graph lies in x∈[-1,2], y,z∈[-5,5], so it embeds injectively on
every even torus of side at least twelve. Any extra torus edges can be deleted.
`audit_gadget_geometry` checks adjacency, disjointness and both censuses.
The construction is invariant under square symmetries and exchange of hubs,
so the same 123 mask orbits cover all 1024 patterns.

At each evaluation point write \(s=S/q\), \(u_0=U/q\), with the same q
for every point. For the innermost rung initialize \((A_1,B_1)=(q,S)\).
Eliminating successive pairs of ladder spins gives

\[
 A_{j+1}=q^3A_j+S^3B_j,\qquad
 B_{j+1}=Sq^2A_j+S^2qB_j.
\]

These are the even and odd coefficients for an internal ladder, with a
common denominator \(q^{3j-2}\). They follow by combining a direct rung
of weight s with a parallel three-part route whose two legs have weight s.
For the two legs attaching the ladder to the original bridge, let L,R be
S or U according to the two original endpoint marks. The route coefficients
are then \((F,G)=(q^2A_4,LRB_4)\). Start the complete bridge coefficients
at \((e,n)=(q,D)\), with D=S or U for its direct bond, and for each of its
one or two rays replace

\[
 (e,n)\longmapsto(eF+nG,\ eG+nF).
\]

This is an exact spin elimination, including all normalization factors.
An axial bridge has polynomial degree 13 and a corner bridge degree 25.
All eight bridge factors therefore have common denominator \(q^{152}\).
Together with the 42 unchanged half-prism edges the local graph has 194
edges. Eliminating the 96 new spins and using the inherited half-prism
Walsh sums gives E and N with the same constant factor
\(2^{26}q^{194}\), independent of S and of the mask. Retaining this constant
across quadrature points is essential. The code also checks the zero-point
normalization against the original prism by the factor \(q^{144}\).

The embedded audit sums all internal spins of each ray literally, for both
boundary signs and all four endpoint mark combinations at three rational
weights. It compares the result with the elimination coefficients. A
separate supplied audit sums the complete corner gadget jointly, without
factorizing its two rays, using a graph built with a different axial
coordinate. Both audit formulas include the spin-count normalization.

## Exact quadrature and the uniform gain

Let \(E_h(s),N_h(s)\) be the even and two-source polynomials of the enlarged
graph and \(D_h(s)=E_h(s)+sN_h(s)\). All coefficients are nonnegative.
For a panel [a,b], put h=b-a, m=(a+b)/2 and
\(M=(D_h(a)+D_h(b))/2\). Convexity bounds D by its secant. The tangent
of 1/x at M, evaluated on that secant, is a positive affine lower bound
for 1/D on the panel. The tangent of N at m is a lower bound for N.
Multiplying and integrating, and using
\(N'(m)\le2(N(b)-N(m))/h\), gives

\[
 \int_a^b \frac{N_h(s)}{D_h(s)}\,ds\ge
 h\left(\frac{N_h(m)}{M}
 -\frac{[N_h(b)-N_h(m)][D_h(b)-D_h(a)]}{6M^2}\right).
\]

The reciprocal affine bound is positive because its minimum equals
\(D_h(a)/M^2>0\). If the numerator tangent is negative anywhere, its
product is still a lower bound, since the true numerator is nonnegative.
Thus the argument does not require a separate positivity assumption on
that tangent.

Use 64 equal panels for the baseline and either 64 or 128 panels for the enriched prism. For each mask use the larger of the two exact enriched lower bounds. Floor each panel lower bound to units of 10^-12. For
each panel retain the larger of this new bound and the original 28-site
bound \(hN_{old}(m)/D_{old}(b)\). The inherited half-spin transforms use
Python integer object arrays; their fixed-sized histograms are exact.
The new factors and all quadrature divisions also use Python integers.

The verifier constructs old and strengthened tables for all masks and takes the exact minimum gain δ, rounded down on the existing integer grid. Since |D(P)| ≥ |P|, the path penalty gains at least δ|P| relative to the original 28-site table.

## Replayed allocation and global transfer bound

Here are the inherited allocation constants in units of 10^-12:

```
AP = (0,4215222181,2714690300,1316371644,0,4215222181,2714690300,1434022110,743199235,0)
AC = (0,0,3001063752,2781200060,1819215790,0,3001063752,2898850527,2562415036,2107611085)
W  = (1133354345,546788397,546788397,95511152,0)
theta = 1465812915
gamma = 8430444182
```

For a hub mask a, set t(a) equal to its transverse bit count plus five
times its opposite axial bit. AP and AC are half-edge charges for path
bonds and chords. W assigns a triple charge: its five entries distinguish
two axial outer directions, exactly one axial direction, equal transverse
directions, perpendicular transverse directions, and opposite transverse
directions. Outer directions point away from the hubs.

`allocation` exhaustively checks the following conditions against the
original table \(\ell_h\). Values in the displayed arrays are divided by
10^12 in these inequalities.

1. On a path bond with two specified occupied outer directions,
   \(AP_{t(a)}+AP_{t(b)}+W_\tau\le\ell_{a,b}\).
2. On a chord whose two masks each contain at least two occupied neighbours,
   \(AC_{t(a)}+AC_{t(b)}\le\ell_{a,b}+\theta\).
3. For every occupied subset S of the six directions and every pair
   B⊂S of path directions, the sum of AP charges on B and AC charges on
   S\B is at least γ. For an incident direction d its type is
   \(\#\{e\in S:e\perp d\}+5\mathbf1_{-d\in S}\).

All charges are nonnegative. Exclude the two endpoints of a path and all
path vertices neighbouring either endpoint, at most fourteen vertices.
Sum the first two inequalities on bonds with interior ends and retain the
half-edge charges at the remaining vertices. The third inequality applies
there. If n is the path length and c=|D(P)|-n is its number of chords, this gives

\[
 I_{old}(P,u)+\theta c\ge\gamma(n-13)_++\sum_i W_{\tau_i}.
\]

Adding the new local gain yields the same inequality with an additional
δn on the right. This addition does not alter any inherited charge or
transfer weight.

The global finite-state graph stores a lifted walk's longest suffix with
length a and endpoint Manhattan distance d satisfying a+d≤18, up to
translation and signed coordinate permutations. Refuse steps onto stored
vertices, then trim to this suffix. An ineligible initial point cannot
become eligible after appending a step. Deleting either end preserves
eligibility. Consequently each stored state is a true suffix, and every
physical move of a vertex-simple torus path belongs to the state's available
direction set A(s). Extra contacts on the torus can only remove available
directions. The last triple is always retained once the path is long enough.

For a noninitial state let j(s)=5-|A(s)|. Let
\(o(s)=1-W_\tau+W_\tau^2/2\), with o=1 before three steps, and put
\(\kappa=(1-\theta)^{-1}\). These bound \(e^{-W_\tau}\) and \(e^\theta\)
from above. The program regenerates a positive integer vector y and verifies
every row of

\[
 D(s)(Hy)(s)\le\Lambda y(s),\qquad
 D(s)=10^{-7}\lceil10^7o(s)\kappa^{j(s)}\rceil,
 \quad\Lambda=C/10^7.
\]

The integer C is the largest verified row bound from the final pass. The checker also verifies C ≤ 47265500. H counts physical labels with multiplicity. The root has its separate
six-label rule. The physical witness is v=y/o, so the inequality controls
\(\kappa^{j(s)}\sum_{d\in A(s)}o(s_d)v(s_d)\).
The extra check \(\min y\ge\theta\max_s(Hy)(s)\) shows that deleting any
label decreases the current sum by at least its fraction θ; multiplying
by one additional κ therefore does not increase it. Repeated deletion
extends the bound to every actual subset of available directions, including
contacts omitted by the finite suffix and by lifting the torus.

Each chord is counted when its later endpoint becomes the tip. Induction
over path extensions, dropping the final positive v at bounded cost and
allowing at most five unpaid contacts at the last tip, gives a constant
C independent of the torus such that

\[
 \sum_{P:|P|=n}e^{\theta c(P)}e^{-\sum_i W_{\tau_i}}\le C\Lambda^n.
\]

This is a direct supersolution proof, not an assumption about convergence
of a spectral-radius iteration.

## Exhaustive arithmetic and embedded audits

The graph has 229,530,081 rows. Canonical words name each coordinate axis
in order of first occurrence, with its first use positive. Used-axis
steps have multiplicity one; a new-axis step has multiplicity twice the
number of unused axes. The trie generates every eligible word by testing
the suffix's child mask and the oldest vertex explicitly. All generated
layer sizes and compressed-index bounds are checked.

If Fs deletes a state's oldest step, a row for any vector x satisfies

\[
 (Hx)(s)=(Hx)(Fs)+\sum_{t\text{ child of }s}m(s,t)[x(t)-x(Ft)]
       -\mathbf1_{\mathrm{close}}x(u_s).
\]

The subtracted closing move is a single physical label hitting the oldest
vertex. Other moves either correspond to a child difference or discard
that oldest vertex and coincide. This identity permits exact streamed row
evaluation without retaining the full adjacency matrix. Witness generation
uses the inherited bounded integer warm start and nine weighted updates.
Only the final read-only exhaustive pass is used as a certificate.

Weights satisfy 2000≤y<2^18. A row has at most six labels, so its sum is
below 6·2^18 and a correction below 7·2^18, safely inside signed 32 bits.
Prefix sums and row products use 64-bit integers; even
6·229530081·2^18<2^63, and the row-product bound is below 2^45.
Local polynomials, panel floors, prices and the final endpoint use
arbitrary-precision integers or fractions. Packed fields have explicit
range checks. NumPy performs no floating-point arithmetic used for acceptance.

In addition to the new geometry and spin-sum audits, the retained verifier:

* compares three old-prism integrals with independent enumeration of all
  2^23 even edge sets and corresponding two-source sets;
* checks three zero-interpolation correlations by direct spin sums;
* verifies the allocation twice, using masks and physical directions;
* audits packed data against ordinary integers;
* compares every memory-10 row with a coordinate walk implementation,
  including the first ten walk counts and full weighted sums through six steps;
* checks sampled decoded states at every depth of the actual memory-18
  graph, followed by the exhaustive final check of every row.

The sampled audits supplement the exhaustive inequality; they do not
replace it. All fail-closed checks use explicit exceptions, including when
Python is run with optimization enabled.

## Thermodynamic conclusion

Combining the allocation, new gain and transfer estimate bounds the
zero-field periodic susceptibility by a constant times

\[
 1+\sum_{n\ge1}(u\Lambda e^{-(\gamma+\delta)})^n.
\]

Set g=γ+δ=8528770687/10^12 and
\(u'=\bigl(\sum_{j=0}^8g^j/j!\bigr)/\Lambda\). The verifier checks u'≥u0 and u'<1
exactly. Positivity of g gives a strict geometric ratio below one at u'
and in a right neighbourhood. Thus the susceptibility is uniformly bounded
on sufficiently large even tori there.

For completeness, finite susceptibility implies zero plus-state spontaneous
magnetization here without a boundary-condition assumption. GHS concavity
and spin-flip symmetry bound the periodic magnetization at field h≥0 by
h times the uniform zero-field susceptibility X. Integrating bounds the
periodic pressure increment by Xh²/2. Periodic and plus-boundary pressures
have the same thermodynamic limit. GKS monotonicity makes the plus-boundary
increment at least hm⁺(K). Hence hm⁺(K)≤Xh²/2; division by h followed by
h→0 gives m⁺(K)=0. Monotonicity in K and the right neighbourhood yield
Kc>atanh(u').

Finally the first twelve positive terms of the atanh series are a rational
lower bound for atanh(u'). Flooring their sum at 10^-12 gives 0.21671397491.
The code checks that it strictly exceeds 0.2167123387 before output.

The classical analytic inputs are GKS correlation monotonicity, GHS
concavity, equality of thermodynamic pressures for periodic and plus
boundaries, and the cited companion upper bound of J. Fröhlich, B. Simon
and T. Spencer, *Commun. Math. Phys.* 50 (1976), 79–95, with Watson's
integral evaluation, *Quart. J. Math.* 10 (1939), 266–276. The exact value
of Kc is not inferred from finite-volume numerics.

## Cubic Ising upper certificate

The upper verifier adapts [laurilehtinen's Apache-2.0 source](https://github.com/laurilehtinen/open-math-agents/blob/cb42a77ae1c4a440730b8b2546a2cd7c180d8c2f/evidence/physics/cubic-lattice-ising-critical-point/laurilehtinen-1/run.py) with a four-channel witness, new reflection tests, and tighter interval integration. The numerical discovery used SciPy, while the independent checker uses NumPy and mpmath.

The cutoff is checked on the twelve sites consisting of the two adjacent centers $o=(0,0,0)$, $e=(1,0,0)$ and their ten other neighbors. As in [PR #230176](https://github.com/lefttosolve2/open-math-agents/pull/230176), translation, the octahedral symmetries and simultaneous spin reversal hold in every even periodic torus and its weak limits. The $2^{10}$ shell assignments give 68 orbits under the cluster stabilizer and spin reversal. We use a mass $p_O$ for each orbit, so an assignment in $O$ has probability $p_O/|O|$. All twelve-site expectations are linear in these 68 nonnegative variables, which sum to one.

### Four conditional residuals

Let $H_x=\sum_{y\sim x}\sigma_y$, $m_x=\tanh(KH_x)$, and $D_{x,a}=(\sigma_x-m_x)\mathbf 1_{\{|H_x|=a\}}$ for $a=0,2,4,6$. Given the spins outside $x$, the conditional expectation of $D_{x,a}$ is zero. Thus
$$
\mathbb E[\sigma_y D_{x,a}]=\mathbf 1_{\{x=y\}}h_a,\qquad
h_a=\mathbb E[(\sigma_x-m_x)^2\mathbf 1_{\{|H_x|=a\}}].
$$
This same conditioning gives $\mathbb E[D_{x,a}D_{y,b}]=0$ when $x\ne y$ are nonadjacent. At $x=y$ the four channels give $\mathrm{diag}(h)$. At adjacent sites let $A_{ab}=\mathbb E[D_{o,a}D_{e,b}]$. Reflection through the middle of the bond makes $A$ symmetric, and the cubic rotation symmetries make it independent of the chosen direction. These expectations all use just the twelve sites.

On a finite torus the covariance of the Fourier mode of $\sigma_x-\sum_a t_aD_{x,a}$ is nonnegative for each real vector $t$. With $s(k)=\sum_{i=1}^3\cos k_i$, this gives
$$
\widehat G(k)\ge 2t^\mathsf T h-t^\mathsf T\{\mathrm{diag}(h)+2s(k)A\}t.
$$
It holds at every torus momentum, so the limiting spectral measure has the same lower bound in the sense of measures. In particular, we can use this density lower bound wherever the signed test polynomial $\Phi$ is positive.

For the rational witness vector $u$, take $t(k)=u/(1+2\rho s(k))$. The checker verifies $|\rho|<1/6$, so the denominator is positive. Let $I_-,J_0,J_1$ be the three signed quadratures in PR #230176. Using its notation, $J_0$ integrates $\Phi_+(1+4\rho s)/(1+2\rho s)^2$ and $J_1$ integrates $\Phi_+s/(1+2\rho s)^2$. Expanding the previous inequality and grouping these two integrals gives
$$
M^2\ge -\lambda_0-\sum_d\lambda_d E_d
 -(\coth(2K)-E_1)I_-
 + J_0\sum_a (2u_a-u_a^2)h_a
 + J_1\left(4\rho\sum_a(u_a^2-u_a)h_a-2u^\mathsf T A u\right).
$$
Here $\Phi(0)=-1$ gives the zero-momentum atom's contribution, and the incumbent rotated infrared upper bound still controls the region $\Phi<0$. The same identity applies to each objective vector in a positive convex combination.

### Reflection positivity after removing shell bonds

For a shell assignment $\eta=(\eta_L,\eta_R)$, write $P(\eta)$ for its probability and $Z_{\rm int}(\eta)=\sum_{\sigma_o,\sigma_e}\exp K\{\sigma_o\sigma_e+\sigma_o\sum\eta_L+\sigma_e\sum\eta_R\}$. Start from the even periodic torus. Delete the two center vertices and all incident bonds. Also delete the four shell bonds joining $(0,\pm1,0)$ to $(1,\pm1,0)$ and $(0,0,\pm1)$ to $(1,0,\pm1)$. The resulting finite graph is reflection invariant under the bond reflection $x\mapsto1-x$. Its shell probability is proportional, with a positive common normalization, to
$$
P(\eta_L,\eta_R)\frac{\exp(-K\sum_{j=1}^4 \eta_L^{j}\eta_R^{j})}
                       {Z_{\rm int}(\eta_L,\eta_R)}.
$$
This follows by summing over the original two centers and then removing the four explicit Gibbs factors. Across both reflection planes of the torus, the undeleted crossing bonds have Boltzmann factor $e^{K\sigma\sigma'}$, a positive semidefinite two-spin matrix. A deleted bond has all-ones factor, also positive semidefinite. Taking tensor products over crossing pairs and contracting with the matching internal half-graph weights proves the $32\times32$ matrix indexed by $(\eta_L,\eta_R)$ is positive semidefinite. Each rational test vector therefore contributes a nonnegative quadratic form in the shell law. Weak convergence preserves each such inequality. The checker uses $x=e^{2K}$, writes $Z_{\rm int}=e^{-11K}\sum x^{(q+11)/2}$ for the four integer energies $q$, and drops the positive common factor $e^{11K}$.

The witness also uses the axial site reflection $y\mapsto-y$ from PR #230176. On an even torus, condition on the spins on the two fixed slices $y=0$ and $y=L$. The open halves are conditionally independent with identical reflected laws, so the conditional expectation of an axial test times its reflected copy is a square. A nonnegative indicator of a fixed-plane assignment preserves this inequality. Summing over the unobserved spins gives the four-by-four axial test matrix in the verifier. The extra equalities arise from congruent spin subsets. The checker verifies every congruence by enumerating signed coordinate permutations and determining the necessary translation.

### Exact dual replay

The witness gives rational Fourier trial vectors, positive multiples of reflection tests and signed multiples of congruence equalities. Subtracting the reflection tests and any signed equality preserves a lower bound for $M^2$. For a mixture of Fourier trial objectives, the integer objective weights are divided by their positive sum. The verifier uses this same sum to scale the other witness weights. It evaluates the remaining linear expression separately in each of the 68 unit-mass orbit distributions. The minimum is a lower bound over all possible orbit masses. The original Watson identity and the finer outward-rounded signed quadrature enclose the three Brillouin-zone integrals. The orbit coefficients are enclosed by interval arithmetic. The checker requires a strictly positive lower endpoint for $M^2$.

### Infrared estimate and spontaneous magnetization

Let $G(x)$ be the two-point function of a subsequential periodic thermodynamic limit and write $E_1=G(e_1)$. Write $s(k)=\sum_i\cos k_i$ and $\varepsilon=3-s$. The periodic two-point spectrum is an atom $M^2\delta_0$ plus a density $\widehat G$ off zero. The rotated reflection-positivity infrared bound gives
$$0\le \varepsilon(k)\widehat G(k)\le\coth(2K)-E_1.$$
This is the rotated bond-weight bound described in PR #230176 and Qiu's preprint. The weight $e^{K\sigma\tau}=V_\sigma^\top V_\tau$ is perturbed by replacing each column $V_\sigma$ at $x$ with $R(2h_x)V_\sigma$, where $R$ is a planar rotation. Reflected site blocks have the same partition function as the unshifted model since a common rotation preserves the inner products. The reflection-positivity chessboard inequality bounds the perturbed partition function by the unshifted one. Its second derivative in a nonconstant Fourier direction gives the displayed infrared bound on finite even tori. The same bound passes to weak limits off zero. The plus-state two-point function dominates the periodic one by Griffiths' inequality and clusters to $(m^+)^2$. Consequently $M^2>0$ implies $m^+(K)>0$.

### Signed midpoint integration

Write $I_-=W+\int R$ with $W=\int\varepsilon^{-1}$ and $R=([-\Phi]_+-1)/\varepsilon$. The AGM formula encloses $W$. On the box containing zero, the ratios $(1-F_d)/\varepsilon$ are bounded analytically in the variables $u_i=1-\cos k_i$. These are the six explicit bounds in the source proof. On smooth boxes, the verifier uses the following signed enclosure for each of $R$ and the two $J$ integrands.

Let $A_i$ be averaging in the $i$th coordinate and $E_i$ evaluation at that coordinate's midpoint. For a box with half-width $\delta$, one-dimensional Taylor's formula bounds $(A_i-E_i)f$ between $\delta^2 L_i/6$ and $\delta^2 U_i/6$ whenever $L_i\le\partial_{ii}f\le U_i$ on the box. Telescope the box-averaging difference as
$$A_1A_2A_3-E_1E_2E_3
=(A_1-E_1)A_2A_3+E_1(A_2-E_2)A_3+E_1E_2(A_3-E_3).$$
The other averages and evaluations preserve the one-dimensional bounds. Thus the interval for the average is the midpoint value plus $\frac{\delta^2}{6}\sum_i[L_i,U_i]$. For each integrand, the verifier intersects this enclosure with the pointwise interval. Boxes containing a sign change are subdivided, then enclosed pointwise at the final level.

The mesh starts at 64 subdivisions per coordinate, reaches at most 2048, and tracks all box volumes in exact dyadic units. One-dimensional trigonometric values are enclosed with mpmath interval arithmetic. The vectorized bounds use outward-rounded binary64 operations. Volume-weighted block sums of at most 256 values are padded by $10^{-13}$ times the block absolute sum before accumulation in mpmath intervals. Higher precision provides the Watson term and the conditional weights for all 68 orbit rows. The old coupling and the new endpoint are rational.

References are [Qiu, arXiv:2611.31872](https://arxiv.org/abs/2611.31872) for the rotated infrared context, G. N. Watson, *Three triple integrals*, Q. J. Math. 10 (1939), 266–276 for the AGM evaluation, and J. Fröhlich, R. Israel, E. H. Lieb and B. Simon, *Phase transitions and reflection positivity. I*, Commun. Math. Phys. 62 (1978), 1–34 for reflection positivity and the chessboard inequality.

The adaptation was prepared with Codex (gpt-6.2-sol). Verification uses Python, NumPy and mpmath in the project's isolated checker.


The official sandbox reproduced this enclosure in 425 seconds on compute-01, job 904.

The 128-panel computation leaves the original 64-panel baseline allocation in place and yields an exact uniform lower gain of 98880449 units of 10^-12.

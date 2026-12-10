# Certified enclosure for the simple cubic Ising critical point

The enclosure is $K_c\in [0.2167123387, 0.229122]$. Both endpoints improve the pending bounds from PRs #222643 and #230176.

## Cubic Ising lower certificate

The path expansion, allocation and transfer proof are from [futurum-dev's PR #222643](https://github.com/lefttosolve2/open-math-agents/pull/222643), building on [Qiu, arXiv:2611.31872](https://arxiv.org/abs/2611.31872). See the [pinned source proof and implementation](https://github.com/futurum-dev/open-math-agents/tree/e92aa68f7f1f30dad369f9ee6decb63007008f4a/evidence/physics/cubic-lattice-ising-critical-point/futurum-dev-1). The changes strengthen each local integral in the allocation uniformly. The existing memory-18 certificate is verified again.

For even tori of side at least eight let $u=\tanh K$, and let $E$ be the high-temperature even-subgraph polynomial. Selecting a shortest path $P$ in each two-source edge set prohibits every chord of that path from occurring in the set. Removing $P$ leaves an even remainder avoiding all bonds $D(P)$ between vertices of $P$. For each fixed $P$, the sum over remainders is bounded by $E$ with all $D(P)$ weights set to zero. Normalizing by the original $E$ gives a path weight $u^{|P|}\exp[-I(P,u)]$, with
$$I(P,u)=\sum_{e\in D(P)}\int_0^u\frac{C_e(s)}{1+sC_e(s)}\,ds.$$
This follows by setting all $D(P)$ weights to $s$ and differentiating $\log E$ as they increase from zero to $u$. Here $C_e(s)$ is the correlation across $e$ after deleting $e$ from the interpolating graph.

### Enlarging the prism and bounding the integral

Fix $u_0=0.21336$ and assume $u\ge u_0$. In the original prism for $e$, the two central layers are the squares $|y|,|z|\le1$ and the two end layers are axial crosses. The 28-site subgraph excludes $e$. The ten neighbours at the two hubs carry their actual path membership marks, and all other sites are marked occupied. At $0\le s\le u_0$ each bond gets weight $s$ if both ends are marked and $u_0$ otherwise. These weights are at most those of the interpolating torus. Griffiths monotonicity and monotonicity of $C/(1+sC)$ in $C$ lower bound the contribution of each $e$ by the corresponding prism integral over $[0,u_0]$.

For each of the eight transverse bridges joining the two central squares, extend its nonzero transverse coordinates one at a time outward by one unit. Each extension creates a three-edge path between the original bridge endpoints, with two new internal sites. This adds one route at each of four axial bridges and two routes at each of four corner bridges. The 24 new sites are distinct and remain inside $|y|,|z|\le2$. Mark them occupied and keep their route bonds. The assignment is still bounded by the physical couplings, and the comparison applies for every pattern. Any other pairs of adjacent sites can be left unbonded.

Summing a route's two new spins replaces it, up to a constant, by $1+b\sigma\tau$ with $b$ the product of its three weights. Multiply these factors with the direct bridge factor $1+a\sigma\tau$. For one route the even and odd coefficients are $1+ab$ and $a+b$. For two identical routes they are $1+b^2+2ab$ and $a(1+b^2)+2b$. The verifier audits these formulas by direct internal-spin summation, checks lattice adjacency and distinctness, and evaluates the exact resulting even and two-source polynomials $E_h,N_h$ for all 123 symmetry representatives. Its Walsh transforms on the old prism halves use the same fixed scale at endpoints and midpoints. The four axial and four corner factors for the expanded prism use denominators $q^4$ and $q^7$ respectively when the common input denominator is $q$. The polynomials have nonnegative coefficients by the high-temperature expansion on the enlarged subgraph.

For an integration panel $[a,b]$, write $h=b-a$, $m=(a+b)/2$, $D=E_h+sN_h$ and $M=(D(a)+D(b))/2$. The secant lies above $D$ by convexity. Evaluating the tangent of $1/x$ at $M$ on this secant gives a positive affine lower bound for $1/D(s)$. Multiply it by the tangent lower bound for $N_h(s)$ at $m$ and average over the panel. The only correction to $N_h(m)/M$ is the product of the two slopes times $h^2/12$. Using $N_h'(m)\le 2[N_h(b)-N_h(m)]/h$ gives the panel lower bound
$$h\left(\frac{N_h(m)}{M}
-\frac{[N_h(b)-N_h(m)][D(b)-D(a)]}{6M^2}\right).$$
The code floors the panel bounds to units of $10^{-12}$, using the original right-end denominator bound whenever it is stronger. It computes both old and new tables and verifies a minimum increase of $95243223\cdot10^{-12}$ over all masks. Consequently $I(P,u)$ increases by at least $\delta|D(P)|\ge\delta|P|$ relative to the original table bound, where $\delta$ is the minimum increase.

### From the local gain to the endpoint

The original exact allocation of path, chord and triple charges gives $I(P,u)+\theta c(P)\ge\gamma(|P|-13)_++\sum_i w_{\tau_i}$ with the old table. The new right-hand side adds $\delta|P|$. The memory-18 graph tracks the suffix with length plus tip displacement at most 18. Its positive integer vector verifies the weighted transfer cap $\Lambda=47265500/10^7$ over all 229,530,081 rows. The subset check also verifies that omitting physical directions where the actual walk has extra contacts cannot exceed the same bound. Thus the sum of weighted length-$n$ path terms is at most a constant times $(u\Lambda e^{-(\gamma+\delta)})^n$, uniformly on the tori. The source proof gives the allocation and transfer inductions in detail. The program evaluates their integer conditions on the original witness and uses the increased gain only in the final geometric-series ratio.

The program takes $u'= [1+g+g^2/2+g^3/6]/\Lambda$ with $g=\gamma+\delta$. It checks $u'\ge u_0$ and uses $1+g+g^2/2+g^3/6<e^g$ to bound the susceptibility uniformly through a right neighbourhood of $u'$. GHS bounds the periodic pressure increment in a uniform field by one half the susceptibility bound times the field squared. The plus-boundary pressure has the same limit, while its increment is at least the field times the spontaneous magnetization. Comparing at fields tending to zero gives vanishing spontaneous magnetization, as detailed in the source proof. Flooring the positive-term rational truncation of $\operatorname{atanh}(u')$ at $10^{-10}$ yields $K_c\ge0.2167123387$.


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


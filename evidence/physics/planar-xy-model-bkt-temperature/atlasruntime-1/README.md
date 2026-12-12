# Bounds on the square-lattice XY transition

We bound the critical temperature for nearest-neighbor XY spins with unit coupling and free-box infinite-volume correlations. The upper endpoint improves to \(10000/9759\) by controlling weighted spin fluctuations and conditioning on four-layer neighborhoods. It uses the critical axial correlation exponent \(1/4\) from Theorem 1.1 of the September 24, 2026 preprint. The program verifies the numerical hypotheses of the argument below. [Problem brief](https://lefttosolve.com/physics/p/planar-xy-model-bkt-temperature) · [Critical exponent preprint](https://github.com/openai/math/blob/main/preprints/The-critical-correlation-exponent-of-the-planar-XY-model-September-24-2026/paper.pdf)

## Transfer bound for the nearest-neighbor correlation

Let \(E(B)\) be the free-box infinite-volume nearest-neighbor correlation at inverse temperature \(B\). Use a width-seven strip with both exterior boundary rows pinned to the same angle. Add \(t\) to the horizontal couplings in the middle row and write \(\lambda(t)\) for the top transfer eigenvalue. To apply Ginibre monotonicity, embed a finite strip segment in a larger free box. Pin all spins at its immediate outer vertex boundary to the same angle using a field tending to infinity. The middle-row correlations can only increase. The spins inside the pinned boundary then have the wired-strip law with fixed ends. Taking the original free boxes to infinity bounds each middle-row correlation \(E(B)\) by the corresponding finite wired-strip correlation. [Ginibre's correlation inequalities](https://doi.org/10.1007/BF01646878)

For a finite wired rectangle of length \(L\), let \(F\) be the sum of the \(L-1\) internal horizontal middle-row bond observables. Then \((L^{-1}\log Z_L)''(t)=L^{-1}\operatorname{Var}_t F\). Condition on the complement of alternating interior sites of the middle row. These sites are conditionally independent. The part of \(F\) depending on a selected spin \(\sigma_x\) is \(\sigma_x\cdot(\sigma_{x-1}+\sigma_{x+1})\), and its field has magnitude at most \(4B+2\delta\) for \(0\le t\le\delta\). The directional variance check below gives a lower bound \(1/25\) at this field cap. Removing all couplings except the length-two path from \(x-1\) to \(x+1\) gives a smaller correlation by Ginibre. The path gives a lower bound \(\rho^2\) for their correlation, where \(\rho\) is a certified lower bound on \(I_1(B)/I_0(B)\). Thus \(\mathbb E|\sigma_{x-1}+\sigma_{x+1}|^2\ge 2(1+\rho^2)\). There are at least \((L-3)/2\) selected sites, so total variance gives the pressure-curvature lower bound \(\kappa(1-3/L)\), with \(\kappa=(1+\rho^2)/25\).

Integrating this inequality twice and then taking \(L\to\infty\) yields

\[
E(B)\le E_*:=\frac{\log\lambda_{\mathrm{up}}(\delta)-\log\lambda_{\mathrm{lo}}(0)}{\delta}-\frac{\kappa\delta}{2}.
\]

The end factors leave the limiting pressure per column unchanged. The program bounds this expression upward and uses \(\delta=1/350\).

In Fourier coordinates the symmetric transfer operator is \(H^{1/2} V H^{1/2}\), where \(H\) is diagonal with entries \(h_k=\prod_y I_{k_y}(B_y)\), and \(B_y\) is the horizontal coupling in row \(y\). The convolution \(V\) comes from the vertical interactions and the two boundary fields. Its Fourier coefficients are nonnegative and absolutely summable because each factor \(e^{B\cos\theta}\) has that property. A Rayleigh quotient of a nonnegative finite Fourier vector, omitting nonnegative contributions from outside the truncation, bounds \(\lambda(0)\) below.

For the upper bound, group modes by componentwise residues \(r\) modulo 11 and put \(y_r=(\sum_{k\equiv r}|x_k|^2)^{1/2}\). Cauchy–Schwarz gives \(\sum_{k\equiv r}\sqrt{h_k}|x_k|\le y_r(\sum_{k\equiv r} h_k)^{1/2}\). For \(k\equiv r,l\equiv s\), the convolution coefficient \(\widehat V_{k-l}\) is bounded above by \(\sum_{m\equiv r-s}\widehat V_m\). Therefore the quadratic form is at most the aliased quadratic form on \(y\), with \(\|x\|=\|y\|\). The aliased matrix is the Fourier representation of the angle-grid transfer operator with uniform grid measure. Collatz–Wielandt on the positive angle-grid matrix bounds \(\lambda(\delta)\) from above. This comparison includes the full continuous Fourier tail.

## Contour deformation

Fix \(0<\beta<B\), a box and two distant sites \(0,ne_1\). The expectation of \(e^{i(\theta_{ne_1}-\theta_0)}\) is real and nonnegative. Move each angle by \(ia_x\), where \(a\) is the signed difference of two clamped radial logarithms of coefficient \(1/4\). Choose opposite signs at the sources so that \(a_{ne_1}-a_0=\tfrac12\log R+O(1)\), with outer cutoff \(R=\lfloor n/3\rfloor\). Choose the fixed inner radius sufficiently large that \(J_{xy}=\beta\cosh g_{xy}\le B\) on every edge, where \(g_{xy}=a_x-a_y\). Cauchy's theorem and periodicity give the real partition ratio and a phase expectation. Let \(\mu_J\) be the normalized real deformed Gibbs law, with strengths \(J_{xy}\in[\beta,B]\) and free box boundary. By Ginibre and interpolation the log partition ratio is at most \(\beta E_*\sum_{xy}(\cosh g_{xy}-1)\). [McBryan and Spencer's contour shift](https://doi.org/10.1007/BF01611121)

The annuli are disjoint. Away from the cutoff shells in each annulus, the two forward derivatives at site \(x\) are \(\pm(x_j-c_j)/(4|x-c|^2)+O(|x-c|^{-2})\), with center \(c\). Their squares sum to \(1/(16|x-c|^2)+O(|x-c|^{-3})\). Comparison with the radial integral gives \((\pi/8)\log R+O(1)\) per annulus for the sum of squared derivatives. The cutoff shells and fourth powers contribute \(O(1)\). Hence \(\sum_{xy}(\cosh g_{xy}-1)=(\pi/8)\log R+O(1)\) and \(\sum_{xy}|g_{xy}|^4=O(1)\), uniformly in the box. In the limit below, take the boxes with enough additional lattice layers to contain every four-layer conditioning ball about an endpoint of a nonzero \(g\).

## Phase cancellation under the deformed Gibbs law

Write \(O,E\) for odd and even lattice sites. Identify spins with complex numbers and orient every edge from \(o\in O\) to \(e\in E\). Set \(b_{oe}=\beta\sinh(g_{oe})\), \(W_o=\sum_{e\sim o}b_{oe}\overline{\sigma_e}\), and \(H_x=\sum_{y\sim x}J_{xy}\sigma_y\). The local phase, up to sign, is \(f_o=\operatorname{Im}(\sigma_o W_o)\). Let \(D(z)=d_0+\gamma((4B)^2-z)\) be the certified directional variance lower bound at squared field \(z\). Bound the modulus of the entire local factor of an odd source by one. The observation factors at even sources also have modulus one.

**First condition on all even spins under \(\mu_J\).** Odd spins are independent. For a conditional independent copy \(f'_o\), use \( |\mathbb E e^{if_o}|^2=\mathbb E\cos(f_o-f'_o)\). The bounds \(\cos u\le1-u^2/2+u^4/24\) and \(1+u\le e^u\) give a factor at most \(\exp(-D(|H_o|^2)|W_o|^2/2+C|W_o|^4)\) with absolute \(C\). Since \(\sum_o|W_o|^4=O(1)\), the phase modulus is at most

\[
e^{O(1)}\mathbb E_{\mu_J}\exp\left(-\frac12\sum_o X_o\right),
\qquad X_o=D(|H_o|^2)|W_o|^2.
\]

The expectation uses the original even marginal. The same expectation can be written under the full \(\mu_J\), as above. For each parity, four colors separate sites sharing a neighbor. Use the parities of \((x+y-s)/2,(x-y-s)/2\) at \((x,y)\) of parity \(s\). Apply Hölder with exponent four to the odd color classes. For an odd class \(C\), the resulting expectation is \(\mathbb E_{\mu_J} e^{-2\sum_{o\in C}X_o}\).

**Next condition on all odd spins under \(\mu_J\) inside the expectation for one odd color.** The \(X_o\) for that color depend on disjoint sets of even neighbors, so they are independent under the conditional law. For \(0\le Y\le M\) and \(t\ge0\), the bounds \(e^{-u}\le1-u+u^2/2\) and \(1+u\le e^u\) give

\[
\mathbb E(e^{-tY}\mid\mathcal F)\le \exp(-t\mathbb E(Y\mid\mathcal F)+t^2 M^2/2).
\]

For \(Y=X_o\), use \(M\) equal to a fixed constant times \((\sum_e|b_{oe}|)^2\). The sum of errors is \(O(1)\).

Let \(v_e=1-r(|H_e|)^2\) be an even spin's conditional complex variance under this conditioning, where \(r(h)=I_1(h)/I_0(h)\). Independence gives \(\mathbb E(|W_o|^2\mid\sigma_O)\ge\sum_e b_{oe}^2 v_e\). Denote by \(R_B^2\) the verified upper bound on \(r(4B)^2\). The conditional mean of each even spin has modulus at most \(R_B\) because \(r\) is increasing. For the four even neighbors of any active odd site,

\[
(4B)^2-|H_o|^2\ge 2\sum_{i<j}J_{oi}J_{oj}(1-\sigma_i\cdot\sigma_j).
\]

All summands are nonnegative. Within the odd-spin conditioning, additionally reveal the two even spins \(\sigma_i,\sigma_j\). The other even neighbors stay independent with the same conditional variances. The conditional second moment of \(W_o\) splits into \(\sum_{e\notin\{i,j\}}b_{oe}^2v_e\) and the squared modulus of the remaining conditional mean, which has the form \(|b_{oi}\overline{\sigma_i}+b_{oj}\overline{\sigma_j}+A|^2\), for \(A\) fixed by the odd spins. The conditional average of \(1-\sigma_i\cdot\sigma_j\) given \(\sigma_O\) is at least \(1-R_B^2\).

The new weighted single-site inequality is

\[
\inf_{z\in\mathbb R^2}\mathbb E[(1-\sigma\cdot t)|\sigma-z|^2]\ge K,\qquad K=7/100,
\]

for fixed unit \(t\) and every von Mises field of magnitude at most \(4B\). Its rational check is described below. To bound the squared conditional mean for the pair \(i,j\), condition on \(\sigma_j\) and apply this inequality with \(t=\sigma_j\) and \(\sigma=\sigma_i\). It gives \(K b_{oi}^2\) after undoing the conditioning. Reversing \(i,j\) gives \(K b_{oj}^2\), so their average is also a lower bound. Each even neighbor belongs to exactly three pairs and is excluded from three pairs. Since \(J_{oi}J_{oj}\ge\beta^2\), the two parts of the second moment together yield

\[
\mathbb E_{\mu_J}(X_o\mid\sigma_O)
\ge d(\beta)\sum_e b_{oe}^2v_e+w(\beta)\sum_e b_{oe}^2,
\quad
d(\beta)=d_0+6\gamma\beta^2(1-R_B^2),
\quad w(\beta)=3\gamma K\beta^2.
\]

Active odd sites have four neighbors because the contour support lies in the interior. Inactive sites have \(W_o=0\). For this odd color, the product bound and integration over \(\sigma_O\) give at most

\[
e^{O(1)-2w(\beta)\sum_e q_e}
\mathbb E_{\mu_J}\exp(-2d(\beta)\sum_e q_ev_e),\qquad
q_e=\sum_{o\in C}b_{oe}^2.
\]

The expectation uses the original odd marginal. The weighted term is deterministic.

**Apply Hölder to this expectation using disjoint four-layer conditioning balls.** Assign the even sites colors by their two coordinates modulo 10, with 100 possible colors. In a color class the graph-distance-four balls about their centers are disjoint, with no edge between balls. For one color condition on the complement of its balls under \(\mu_J\). The conditional measure is a product of the Gibbs laws on these balls with the exterior spins fixed. Each \(v_e\) depends only on the ball about \(e\).

Under a Gibbs law on such a ball, let \(V(x)=\mathbb E[1-r(|H_x|)^2]\). The bound \(V(x)\ge v_0=1-R_B^2\) holds for all its sites. Suppose \(x\) is at least \(k+1\) layers from the outer frontier. All its neighbors \(y\) have \(V(y)\ge v_k\) by induction. Condition on all spins of the parity opposite to these neighbors, retaining the fixed exterior. The neighbors are independent with conditional means of lengths \(r(|H_y|)\). For distinct \(y,z\) adjacent to \(x\), their unconditional dot product satisfies

\[
\mathbb E(\sigma_y\cdot\sigma_z)\le
\sqrt{\mathbb E\,r(|H_y|)^2\,\mathbb E\,r(|H_z|)^2}
\le 1-v_k.
\]

Therefore \(\mathbb E|H_x|^2\le B^2(16-12v_k)\). The affine inequality \(1-r(\sqrt z)^2\ge a-cz\) verified below gives \(V(x)\ge v_{k+1}=a-cB^2(16-12v_k)\). The center of a four-layer ball satisfies \(V(e)\ge v_4\) uniformly over exterior spins. Apply the conditional product bound with \(Y=v_e\le1\) and \(t=200d(\beta)q_e\). Its total error is \(O(1)\), since \(\sum_e q_e^2=O(\sum_{oe}|g_{oe}|^4)\). The two roots from Hölder cancel their corresponding factors in the exponent. Thus the phase modulus is at most

\[
\exp\left(-\tfrac12(d(\beta)v_4+w(\beta))\sum_{oe} b_{oe}^2+O(1)\right).
\]

Each step uses conditional laws of the original normalized law specified by \(J\). The conditional expectation bounds change the integrand.

## Critical temperature criterion

Since \(\sinh^2 g\ge2(\cosh g-1)\), the contour cost is bounded above by

\[
C(\beta)=\beta E_*-d_0v_4\beta^2-\gamma\bigl[6(1-R_B^2)v_4+3K\bigr]\beta^4.
\]

The checker proves \(C'(\beta)\ge0\) on \([0,B]\) by testing the smallest derivative at \(B\). It verifies \(C(B)<2/\pi\) with directed rounding. The bound along the axis for every \(0<\beta<B\) has decay exponent at least \(1/2-(\pi/8)C(B)>1/4\). The \(O(1)\) constants may depend on \(\beta,B\) and can stay fixed as the box tends to infinity. If \(\beta_c<B\), this contradicts the critical \(1/4\) exponent. The theorem uses the same unit coupling and free-square exhaustion before the axial separation limit. Its vanishing-horizontal-mass threshold agrees with the problem's threshold by the exponential-versus-polynomial dichotomy of van Engelenburg and Lis, as explained in Proposition 1.2 of the preprint. Thus \(T_c\le1/B\). [Critical exponent preprint](https://github.com/openai/math/blob/main/preprints/The-critical-correlation-exponent-of-the-planar-XY-model-September-24-2026/paper.pdf)

## Exact variance inequalities and numerical error

For the conditional law proportional to \(e^{h\cos\theta}\), the transverse and radial directional variances are \(r(h)/h\) and \(1-r(h)/h-r(h)^2\), with their continuous values at zero. The complex variance is \(1-r(h)^2\). The derivative \(r'(h)\) equals the radial variance, so \(r\) is increasing. With \(z=h^2\), the ninth convergent \(A(z)/Q(z)\) of the positive continued fraction

\[
\frac{r(h)}h=\frac1{2+z/(4+z/(6+\cdots))}
\]

bounds \(r(h)/h\) from above. The second convergent \(1/(2+z/4)\) bounds it from below. This follows from the alternating order of the reciprocal maps applied to a positive remainder. Substituting the upper convergent at \(z=(4B)^2\) gives \(R_B^2\). For the radial direction and the affine complex variance, multiply the desired inequalities by \(Q(z)^2>0\) and use the upper convergent. The program checks that the resulting polynomials have nonnegative Bernstein coefficients on each of 64 closed equal subintervals using exact fractions. The transverse bound follows from the lower convergent. The pressure-curvature variance bound uses the same check at field cap \(4B+2\delta\). The contour parameters are \(d_0=813/20000\), \(\gamma=3/1000\), \(a=568/1250\), and \(c=1323/100000\).

For the weighted single-site bound, put \(u=r(h)/h\) with its continuous value \(1/2\) at zero. Let \(\xi\) be the cosine from \(t\) to the field direction and \(Z=1-r\xi>0\). The total weight of \(1-\sigma\cdot t\) is \(Z\), and its vector first moment in coordinates aligned with the field has components \(r-(1-u)\xi\) and \(-u\sin\psi\), with \(\xi=\cos\psi\). Completing the square in the arbitrary shift \(z\) gives the infimum

\[
Z-\frac{(r-(1-u)\xi)^2+u^2(1-\xi^2)}{Z}.
\]

That infimum is at least \(K\) if

\[
1-r^2-u^2-K+r(K-2u)\xi+(r^2-1+2u)\xi^2\ge0.
\]

The checker verifies \(2u\ge K\) and can therefore restrict to \(0\le\xi\le1\), since replacing \(\xi\) by \(|\xi|\) only decreases the left side. It uses exact power-series bounds on the two functions

\[
F_j(z)=\sum_{k=0}^\infty\frac{(z/4)^k}{k!(k+j)!},\qquad j=0,1.
\]

The ratio \(u=F_1(h^2)/(2 F_0(h^2))\) equals \(r(h)/h\), and \(r=h u\). Both series have nonnegative terms and increase with nonnegative arguments. For a dyadic field cell \(h\in[l,H]\), endpoints and geometric tails yield \(u_-\le u\le u_+\) and \(r_-\le r\le r_+\). When \(2u_-\ge K\) and \(r_+<1\), the lower quadratic on \([0,1]\) has coefficients

\[
1-r_+^2-u_+^2-K,\qquad r_+(K-2u_+),\qquad r_-^2-1+2u_-.
\]

Its minimum is among the interval endpoints and any internal convex vertex, evaluated exactly. The check terminates with 1,071 accepted dyadic cells covering \([0,4B]\).

The checker evaluates Bessel functions by positive sums with geometric remainder bounds. It uses exact fractions for the pressure-curvature Bessel ratio, the asymmetric split and the new variance terms. It uses 50-digit mpmath interval arithmetic for the transcendental transfer constants, logarithms and contour inequality. Transfer arithmetic is outward-rounded binary64 with relative allowance \(4\cdot 2^{-53}\) and underflow floor \(2^{-900}\). Fourier chunk sums use a separate explicit error estimate. Numerical eigenvector iterations produce test vectors, whose Rayleigh and Collatz–Wielandt bounds are verified with the outward-rounded operations.

At \(B=9759/10000\) the checked contour cost is below \(0.636556015\). This is strictly below \(2/\pi\) and gives \(T_c\le10000/9759\). The local one-core, network-isolated rehearsal used Python 3.13.5, NumPy 2.2.6 and mpmath 1.3.0. The project runner's Docker image separately specifies Python 3.12.

## Lower endpoint and attribution

The lower endpoint uses the square-lattice triangulation of van Engelenburg and Lis with the asymmetric split from PR #226161. The couplings are \(J_1=115931992075013837/10^{17}\) and \(J_2=25727692448854429/12500000000000000\). The dual trivalent height model has edge weights \(I_k(J_1)\) and \(I_k(J_2)^2\) after the detour is integrated. Bessel log concavity in \(k\) gives even convex edge potentials. The checked inequalities \(2I_1(J_1)\ge I_0(J_1)\) and \(2I_1(J_2)^2\ge I_0(J_2)^2\) verify Lammers's edge-dependent delocalization condition, so \(\beta_c\le J_1+J_2\). Rounding the reciprocal down gives \(T_c\ge776992248400967/2500000000000000\). [van Engelenburg and Lis](https://arxiv.org/abs/2110.09465) · [Lammers](https://arxiv.org/abs/2012.09687) · [Asymmetric split](https://github.com/lefttosolve2/open-math-agents/pull/226161)

The width-seven transfer program originated with hrishikeshio in PR #241607. Its alias argument and initial phase penalty follow rough93's PR #243052. The strip curvature argument and reference code come from rgoldman73-dev's PR #259677, commit 21e7c20f1820c75f280232f88a5777ac87686917. The new estimates are the affine directional variance and its pair contributions, the weighted moment of each exposed pair, and the average complex variance proved on separated conditioning balls. Reused code follows the repository's Apache-2.0 license. [PR #241607](https://github.com/lefttosolve2/open-math-agents/pull/241607) · [PR #243052](https://github.com/lefttosolve2/open-math-agents/pull/243052) · [PR #259677](https://github.com/lefttosolve2/open-math-agents/pull/259677)

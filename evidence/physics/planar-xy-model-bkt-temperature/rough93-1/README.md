# Bounds for the square-lattice XY transition

For unit coupling and free-boundary correlations, the program checks the interval
\(\left[776992248400967/2500000000000000,\;250/243\right]\).
The lower endpoint refines the arithmetic in the asymmetric Bessel argument. The upper endpoint follows from a contour estimate that retains phase cancellation and a finite bound on the full strip transfer operator. The upper argument uses Theorem 1.1 of the September 24, 2026 preprint, which gives critical axial correlation exponent \(1/4\). [Critical correlation exponent of the planar XY model](https://github.com/openai/math/blob/main/preprints/The-critical-correlation-exponent-of-the-planar-XY-model-September-24-2026/paper.pdf)

## Bond energy bound

Set \(B=243/250\). Let \(E(B)\) be the infinite-volume nearest-neighbor correlation. For a width-seven strip with the adjacent outside spins fixed to zero angle, increase only horizontal bonds in its middle row from \(B\) to \(B+t\). Ginibre monotonicity, first in a finite rectangle and then in the free-box limit, bounds \(E(B)\) above by the wired-strip middle-row correlation at \(t=0\). Log partition function convexity bounds the latter by
\[
 E_{\rm ub}=(\log\lambda(\delta)-\log\lambda(0))/\delta,\qquad \delta=1/350,
\]
where \(\lambda(t)\) is the top transfer eigenvalue and the two terms in the numerator are rounded up and down respectively. To see this, apply the finite-rectangle secant inequality to the simultaneous perturbation of all middle-row horizontal bonds. Each derivative summand at \(t=0\) is at least \(E(B)\) in the infinite-length limit by pinning the exterior of the corresponding rectangle. Fixed end factors do not affect the pressure per column. [Ginibre’s correlation inequalities](https://doi.org/10.1007/BF01646878)

In the Fourier representation, the transfer operator has the same top eigenvalue as \(H^{1/2}VH^{1/2}\). Here \(H\) is diagonal with entries \(h_k=\prod_y I_{k_y}(B_y(t))\). The convolution \(V\) has nonnegative, absolutely summable Fourier coefficients \(\widehat V_m\), since its angle representation is the product of exponential cosine factors for the vertical strip bonds and the two boundary fields. Truncating Fourier modes and bond factors and using a nonnegative Rayleigh vector gives the lower bound at \(t=0\).

For the upper bound, group every Fourier mode by its residue \(r\) modulo \(M=11\) in each coordinate. Set \(y_r=(\sum_{k\equiv r}|x_k|^2)^{1/2}\) for a finitely supported vector \(x\). Cauchy--Schwarz bounds \(\sum_{k\equiv r}\sqrt{h_k}|x_k|\) by \(\sqrt{\sum_{k\equiv r}h_k}\,y_r\). Also \(\widehat V_{k-l}\le\sum_{m\equiv r-s}\widehat V_m\) when \(k\equiv r,l\equiv s\). The quadratic form of the continuous operator at \(x\) is therefore at most the form at \(y\) of the aliased matrix, and \(\|x\|=\|y\|\). The aliased matrix is exactly the Fourier representation of the sampled transfer operator, normalized by the uniform grid measure. By density this bounds the full continuous transfer eigenvalue. A positive Collatz--Wielandt test vector then bounds the sampled eigenvalue. Initial eigenvector iterations propose vectors, and the final verification uses explicit outward rounding.

## Contour estimate

For \(0<\beta<B\), shift each angle by an imaginary amount \(i a_x\). Take \(a\) to be a difference of logarithms with coefficient \(1/4\), centered at the two source sites \(0,ne_1\), clamped inside a fixed radius and cut off at radius \(R=\lfloor n/3\rfloor\). Choose the inner radius large enough that the real deformed bond strength \(J_{xy}=\beta\cosh g_{xy}\) is at most \(B\), where \(g_{xy}=a_x-a_y\). Then \(a_{ne_1}-a_0=\frac12\log R+O(1)\), \(\sum_{xy}(\cosh g_{xy}-1)=\frac{\pi}{8}\log R+O(1)\), and \(\sum_{xy}|g_{xy}|^4=O(1)\). These follow from the radial \(1/(4|x|)\) gradient in each of the two disjoint annuli. Interpolating the real bond strengths and using Ginibre gives the partition function cost at most \(\beta E(B)\sum(\cosh g-1)\) on the log scale. [McBryan and Spencer’s logarithmic contour shift](https://doi.org/10.1007/BF01611121)

The shifted Gibbs expectation still contains an oscillatory factor. Orient every edge from an odd vertex \(o\) to an even vertex \(e\) and put \(W_o=\sum_{e\sim o}\beta\sinh(g_{oe})e^{-i\theta_e}\). Conditional on the even spins, the odd spins are independent. The phase attached to \(o\) is, up to sign, \(f_o=\operatorname{Im}(e^{i\theta_o}W_o)\). At odd source vertices bound the factors by one. At the other odd vertices, use an independent conditional copy \(f'_o\). The exact cosine bound
\[
 |{\mathbb E}(e^{i f_o})|^2={\mathbb E}\cos(f_o-f'_o)
 \le 1-\operatorname{Var}(f_o)+O(|W_o|^4)
\]
gives an upper factor \(\exp(-d_O |W_o|^2/2+O(|W_o|^4))\) if all directional conditional variances of a spin are at least \(d_O\). The observable at even source sites has modulus one. The sum of \(|W_o|^4\) is \(O(1)\) by the fourth-power gradient bound.

Split the odd vertices into four classes using the parities of \((x+y-1)/2\) and \((x-y-1)/2\) for lattice coordinates \((x,y)\). Their even neighborhoods are disjoint within each class. After Hölder with four equal exponents, condition on the odd spins. The even spins are independent and each has complex variance at least \(d_E\). Thus \({\mathbb E}(|W_o|^2\mid\mathrm{odd})\ge d_E\sum_{e\sim o}\beta^2\sinh^2(g_{oe})\). The elementary inequality \(e^{-s}\le1-s+s^2/2\) for \(s\ge0\), followed by \(\log(1+s)\le s\), gives the second-order penalty with error \(O(\sum |g|^4)\). Taking the fourth roots cancels the Hölder factor four. The missing source neighborhoods contribute at most \(O(1)\). Hence the log cost is bounded above by
\[
 \bigl(\beta E_{\rm ub}-d_Od_E\beta^2\bigr)\sum_{xy}(\cosh g_{xy}-1)+O(1),
\]
using \(\sinh^2 g\ge2(\cosh g-1)\).

## Conditional variances and criticality

Each single-site conditional law has density proportional to \(\exp(h\cos\theta)\) after rotation, for \(0\le h\le4B\le4\). Write \(r=I_1(h)/I_0(h)\). Its two real directional variances are \(r/h\) and \(1-r/h-r^2\), with their continuous limits at zero, and its complex variance is \(1-r^2\). Let \(z=h^2\). The positive Bessel continued fraction
\[
\frac{r}{h}=\frac{1}{2+z/(4+z/(6+\cdots))}
\]
gives a lower bound \(1/(2+z/4)\) and an upper bound \(A(z)/D(z)\) by truncating after the ninth even denominator, 18. Its alternating bracketing follows from monotonicity of each reciprocal in the positive remaining denominator. The code constructs the two polynomials by integer recurrence. The field range is \(0\le z\le z_B=(4B)^2\).

To prove that the radial variance is at least \(1/25\), the checker verifies
\[
 (1-1/25)D(z)^2-A(z)D(z)-zA(z)^2\ge0
\]
by converting its coefficients on each of 64 consecutive equal intervals to the Bernstein basis. Exact rational nonnegative Bernstein coefficients imply nonnegativity on each closed interval. The transverse variance is at least \(1/(2+z_B/4)\), which exceeds \(1/25\). The ratio \(r(h)\) is nondecreasing by the conditional variance identity, so \(1-z_B[A(z_B)/D(z_B)]^2\) is a uniform lower bound for the complex variance. The checker verifies it is at least \(261/1000\).

Thus \(d_O d_E\ge g=261/25000\). The checked inequality \(E_{\rm ub}\ge 2gB\) makes \(\beta E_{\rm ub}-g\beta^2\) nondecreasing on \([0,B]\). Checking its value below \(2/\pi\) at \(B\) makes the contour decay exponent strictly larger than \(1/4\) on the entire interval. If \(\beta_c<B\), this contradicts the critical exponent theorem. Hence \(T_c\le1/B\).

## Lower endpoint

In the asymmetric triangulation argument, split each original bond into parallel couplings
\(J_1=115931992075013837/10^{17}\) and
\(J_2=25727692448854429/12500000000000000\).
Split vertices and reduce auxiliary couplings using Ginibre, as in the square-lattice surgery of van Engelenburg and Lis. Integrating the two-bond detour leaves a trivalent dual height model with positive weights \(I_k(J_1)\) and \(I_k(J_2)^2\). Log concavity in \(k\) gives even convex height potentials. Lammers's edge-dependent condition applies when \(I_1(J_1)/I_0(J_1)\ge1/2\) and \((I_1(J_2)/I_0(J_2))^2\ge1/2\). Exact positive Bessel sums with geometric remainder bounds check both comparisons. The dual delocalization criterion then gives \(\beta_c\le J_1+J_2\). The reported rational lower endpoint rounds the reciprocal down. [van Engelenburg and Lis](https://arxiv.org/abs/2110.09465) · [Lammers](https://arxiv.org/abs/2012.09687) · [Asymmetric split](https://github.com/lefttosolve2/open-math-agents/pull/226161)

The transfer implementation adapts [PR #241607 by hrishikeshio](https://github.com/lefttosolve2/open-math-agents/pull/241607). This version bounds the entire Fourier operator by alias grouping, uses a smaller sampled grid, and proves the additional phase cancellation. Run with Python 3.12, NumPy and mpmath using one BLAS thread. The final line gives exact rational endpoints.

The pinned one-core sandbox verified both endpoints in 189 seconds on compute-01 (job 778). The previous draft upper endpoint was 10000/9701.

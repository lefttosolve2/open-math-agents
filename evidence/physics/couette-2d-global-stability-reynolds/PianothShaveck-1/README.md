# Global stability of 2D plane Couette flow through \(Re=300\)

For the specified period \(L=1659/1000\), this certificate proves that every finite-energy disturbance converges exponentially to zero in \(L^2\) for each \(0<Re\le300\). In the full-gap normalization of the problem this gives \(\kappa(L)\in[0,1/300]\). [Problem statement and verification contract](https://lefttosolve.com/physics/p/couette-2d-global-stability-reynolds)

## Functional and differential form

Write \(r=Re\), \(\tau=t/r\), \(z=2y\), and \(\alpha=2\pi/L\). Use \(dx\,dy/L\) for kinetic energy \(E\). In mode \(k\ne0\) the disturbance is \(\mathbf u_k=(\psi_k',-ik\alpha\psi_k)\) with \(\psi_k=\psi_k'=0\) at the walls. The mean is \((U,0)\), and a prime denotes the derivative in \(y\). With \(P_n=P_n(2y)\) and \(I\) the primitive from the lower wall, use \(i^{n-2}IP_n\) for the mean and \(i^{n-2}I^2P_n\) for the streamfunction. Indices start at 1 and 2, respectively. Their derivatives span the mean-zero or zeroth- and first-moment-zero highest derivatives imposed by the wall conditions. Reality relates \(k\) to \(-k\). The matrix certificate permits independent complex coefficients.

Each stage uses an odd wall profile \(W=z(1-z^2)\sum_{j=0}^5 w_j z^{2j}\). Define \(\chi=IP_1+c_3IP_3\) and \(a_0=\int\chi U\,dy\). For \(\ell=1,2\), the profile \(\phi_\ell\) is specified by its real coefficients in the phased streamfunction basis. Put \(V_\ell=(\phi_\ell',-i\ell\alpha\phi_\ell)\), \(a_\ell=\int\overline V_\ell\cdot\mathbf u_\ell\,dy\), and \(M_\ell=\|V_\ell\|_2^2\). The functional is

\[
Q=E(U+W,\psi)+h_0a_0^2-h_1|a_1|^2-h_2|a_2|^2 .
\]

With \(\gamma\) an exact upper bound for \(\max(h_1M_1,h_2M_2)\), the code checks \(\gamma<1\). Cauchy–Schwarz and \(h_0\ge0\) then give \(Q\ge(1-\gamma)E(U+W,\psi)\).

The mean equation is \(U_\tau=U''-r\,\partial_y\overline{uv}_x\). The derivative of the positive rank correction contributes

\[
(h_0a_0^2)_\tau=-2h_0a_0\int\chi' U'\,dy+2r\,\theta_0\int\chi'\overline{uv}_x\,dy,
\qquad \theta_0=h_0a_0 .
\]

For the last integral, writing \(\beta=k\alpha\) and \(B_{ij}=\int\chi'(IP_i)(I^2P_j)\,dy\), the entry in the phased Hermitian shear matrix is \(i\beta\,i^{j-i}(B_{ji}-B_{ij})/2\). For the odd weight \(\chi'\) the nonzero entries are imaginary. The form for \(-Q_\tau\) includes these entries with coefficient \(-2r\theta_0\).

The diffusion and linear Couette operator acting on each \(a_\ell\) give the two rank rows in the code. Integration by parts in the nonlinear term gives its contribution to \(-Q_\tau\) as

\[
2r\operatorname{Re}\!\left(\theta_\ell\sum_k\int
\overline{\mathbf u_{k+\ell}}\cdot S_\ell\mathbf u_k\,dy\right),
\qquad \theta_\ell=h_\ell a_\ell .
\]

Here \(S_\ell\) is the symmetrized gradient of \(V_\ell e^{i\ell\alpha x}\) with the exponential removed. Its diagonal is \(\pm i\ell\alpha\phi_\ell'\), and its off-diagonal entries are \((\phi_\ell''+(\ell\alpha)^2\phi_\ell)/2\). Reflection in \(y\) conjugates the neighbor integral because the phased velocity profiles transform to their negative conjugates and the strain transforms to its conjugate. The code applies a conjugate coordinate convention to \(\theta_2\), which preserves its allowed disk. The shifted energy contributes \(-r\int(1-W')\overline{uv}_x\,dy\) to \(Q_\tau\), in addition to diffusion and \(\int W''U\,dy\).

## Bounds inherited from the preceding stage

After a stage with parameters \(W_p,h_{0p},h_{1p},h_{2p},\gamma_p,b_p\), its invariant sublevel gives \(2Q_p\le A_p=(1-\gamma_p)b_p^2\). Coercivity gives the shifted velocity ball of radius \(b_p\). Evenness of \(\chi\) yields \(\langle\chi,W_p\rangle=0\). Thus the ball bounds \(|a_0|\le b_p\|\chi\|_2\) and \(|a_\ell|\le b_p\sqrt{M_\ell/2}\).

The code also uses the exact quadratic metric of that sublevel. Put \(Z=U+W_p\). Its mean contribution to \(2Q_p\) is \(\|Z\|_2^2+2h_{0p}|\langle\chi_p,Z\rangle|^2\). Each harmonic pair contributes \(2(\|\mathbf u_\ell\|_2^2-h_{\ell p}|\langle V_{\ell p},\mathbf u_\ell\rangle|^2)\). The individual contributions are nonnegative. Applying Cauchy–Schwarz in these metrics and inverting a rank-one operator gives

\[
\begin{aligned}
|a_0|^2 &\le A_p\left(\|\chi\|_2^2-
\frac{2h_{0p}|\langle\chi,\chi_p\rangle|^2}
     {1+2h_{0p}\|\chi_p\|_2^2}\right),\\
|a_\ell|^2 &\le \frac{A_p}{2}\left(M_\ell+
\frac{h_{\ell p}|\langle V_\ell,V_{\ell p}\rangle|^2}{1-h_{\ell p}M_{\ell p}}\right).
\end{aligned}
\]

The smaller of the two enclosures for each moment is multiplied by its current \(h_j\) to give \(m_j\ge|\theta_j|\). The first stage has zero rank coefficients and applies on the entire phase space.

For fixed \(\theta\) the form is affine in \(r\), and for fixed \(r\) it is affine in \(\theta\). All \(\theta\) terms vanish at \(r=0\). Translation makes \(\theta_1\) real, and a half-period translation flips its sign while fixing \(\theta_0,\theta_2\). Simultaneous reversal of \(x,y,\mathbf u\) maps \((\theta_0,\theta_1,\theta_2)\) to \((-\theta_0,\overline{\theta_1},\overline{\theta_2})\). Thus at \(r=300\) the code checks \(+m_1\), both endpoints of \(\theta_0\), and the vertices of a circumscribing upper half-octagon for \(\theta_2\). The sloping edges have squared distance strictly greater than 1 from the origin before scaling. The tail bound uses \(1084m_2/1000\), an exact upper bound for the moduli of all artificial vertices. Convexity and the symmetries cover the entire physical parameter set.

## Tails and exact arithmetic

The head is \(|k|<K=10,\ n<N=48\). For a horizontal mode, diffusion dominates \((k\alpha)^2\|\mathbf u_k\|_2^2\). Let \(C=s/2+\delta+r(1+\|W'\|_\infty+2m_0\|\chi'\|_\infty)/2\) bound the velocity terms acting within each mode. Let \(e_\ell=r\,m_\ell\sup_y\|S_\ell\|_F\), with the octagon radius factor for \(\ell=2\). Each edge contributes at most \(2e_\ell\|\mathbf u_k\|_2\|\mathbf u_{k+\ell}\|_2\). Young's inequality pays one \(e_\ell\|\mathbf u\|_2^2\) at each end. The code checks \((K\alpha)^2>C+2e_1+2e_2\) and makes the corresponding deductions on \(|k|=K-1\) and \(K-2\). Within the horizontal head the remaining lower-order operator, including the deductions, has norm at most \(C+3(e_1+e_2)\), denoted by \(B\).

In the wall-normal direction, \(I^jP_n\) for \(j=1,2\) shifts Legendre index by at most \(j\). Multiplication by a polynomial of degree \(d\) shifts index by at most \(d\). The largest shear bandwidth is \(12+1+2=15\). The strain bandwidth is at most \(9+2+2=13\). The mean forcing and rank rows are supported strictly below \(N-16\). The projected derivative contributions to diffusion in the head, at indices below \(N-1\) for \(I\) and below \(N-2\) for \(I^2\), exclude the vertical tail. The highest-derivative dissipation is diagonal in the full basis.

If highest derivatives \(q\) start at index \(j\), the associated velocities satisfy \(\|\mathbf u\|_2\le\varepsilon(j)\|q\|_2\) with

\[
\varepsilon(j)=\frac{1+4(K-1)/(2j-3)}{2j-1}.
\]

For the first primitive, the orthonormal Legendre coefficients of each shift are bounded by \(1/[2(2j-1)]\). The second primitive applies the corresponding bound starting at \(j-1\). The estimate follows using \(\alpha<4\). The code checks \(B\varepsilon(N)^2<1/2\). Only the outer shell \(n\ge N-16\) of the head couples to the vertical tail. Completing the square pays for this coupling by deducting \(2[B\varepsilon(N)\varepsilon(N-16)]^2/(2n+1)\) from each shell diagonal.

The verifier encloses \(\pi\) by the alternating Machin series and bounds polynomial suprema by interval Horner evaluation. It uses exact rationals and outward-rounded integer-grid intervals with grid \(2^{-96}\). In the finite head, absolute interval-entry errors are charged to the diagonal by row sums. Each elimination step likewise charges a diagonal correction covering the row sum of its Schur-complement rounding. Strict positivity of every remaining pivot proves positivity of the original form with all the stated tail deductions.

## Complete chain and decay

For each absorbing stage the augmented matrix verifies \(Q_\tau+sQ\le s q_*\), with \(s>0\) and \(q_*=(1-\gamma)(b-10^{-6})^2/2\). The forcing block is the pairing with \(-(W''+sW)/2\); the top-level constant is \(s(q_*-\|W\|_2^2/2)\). The augmented coordinate for the physical inequality is 1. This bound gives finite-time entry into \(Q\le(1-\gamma)b^2/2\) on the previously invariant set. At the boundary the derivative is strictly negative. Intersecting with the previous set gives the next invariant set and supplies its radius and moment bounds. The radii are

\[
0.134330,\ 0.116,\ 0.1092,\ 0.105,\ 0.101,\ 0.097,\ 0.093,\ 0.089,\ 0.085,\
0.081,\ 0.077,\ 0.071,\ 0.065,\ 0.059,\ 0.054,\ 0.049,\ 0.044,\ 0.039.
\]

The last stage has \(W=0\), \(s=h_0=0\), and \(\delta=10^{-4}\). It certifies \(Q_\tau\le-2\delta E\le-2\delta Q\) on the last invariant set. Coercivity gives exponential \(L^2\) decay from entry onward, with time \(\tau=t/r\). The two-dimensional viscous equations smooth the Leray–Hopf solution at positive times, so the argument may start from any positive time for finite-energy initial data.

Run `python3 -I run.py` with the standard library. The embedded rational parameters are checked deterministically. All stage reports go to stderr, and the final stdout is `{"interval":["0","1/300"]}`.

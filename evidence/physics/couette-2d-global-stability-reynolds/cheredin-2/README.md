# A research certificate for the Couette bound at L = 1659/1000

The enclosure is `[0, 10/2029]` for `kappa = 1/Re_G(1659/1000)` in full-gap, full-velocity-difference units. It proves decay of every perturbation in the problem's energy space for every `0 < Re <= 2029/10 = 202.9`. Compared with the submitted bound of 200, the exact upper endpoint of the enclosure for `kappa` decreases by about 1.43%. [Certificate for Re = 200](https://github.com/lefttosolve2/open-math-agents/pull/217739)

## Analytic reduction

Use the no-slip, streamwise-periodic real velocity perturbation `u`, with periodic pressure. Let `E = ||u||_2^2/2` and `J = ||grad u||_2^2`. Put `alpha = 2*pi/L`. The projection on the streamwise-constant sine mode is `c0 = L^(-1/2) int u_1 sin(2*pi*y)` over the channel. The projections `z1,z2` on the two complex velocity modes `W_j = (-phi_j', i*alpha*phi_j) exp(i*alpha*x)` use the velocity inner product and have energy `|z1|^2+|z2|^2`. The shapes `phi_j` are Gram–Schmidt orthonormalizations of the two rational-coefficient modes in the code, for the inner product `L int (conj(phi') psi' + alpha^2 conj(phi) psi)`. Define

```text
V = E^2 + 2*g0*c0*E + g1*E + 2*g2*Re(conj(z1)*z2).
```

The square root coordinates `q0,q1,q2` describe the remaining energy in the mean, first and higher streamwise Fourier sectors, respectively. If `X = (c0, Re z1, Im z1, Re z2, Im z2, q0, q1, q2)`, then `E = sum X_i^2`. In the notation of Zhang's preprint, we use the fixed-viscosity estimate in the proposition with conclusion `D(u;nu*) <= S(X(u))` in the section “The Lyapunov inequality at ν = ν*”. Its hypotheses are C1–C4 and the Gram inequality in C6. The estimate applies to arbitrary clamped polynomial modes after the energy-operator residuals are included. With the mean-mode and transport estimates sharpened as below, the expressions are `Phi = 2E + 2g0 c0 + g1`, `S = 2 Lam Phi + g0 Sig0 + g2 Sig2`, and `P = -S - r E^2`. The certificate below checks `P >= 0` identically in all eight real variables. The fixed-viscosity estimate therefore gives `dV/dt <= -r E^2` at `nu* = 10/2029`. See Zhang's sections on the setting, certificate conditions and derivative estimate, which include the Navier–Stokes energy identity and all bounds on the projected derivatives. [Zhang preprint and deposit](https://doi.org/10.5281/zenodo.24031059)

### Orthogonal projection in the mean-mode estimate

We sharpen the estimate of the mixed first-harmonic term in Zhang's mean-flow proposition. Put `v_j=(-phi_j', i*alpha*phi_j)` for the two orthonormal first-harmonic velocity profiles. Use the Hilbert-space norm `||v||_L^2 = L int |v|^2` and let `Pi` be the orthogonal projection in this full complex vector space onto the span of `v1,v2`. Write the first Fourier coefficient of the velocity as `g+f` with `g = z1*v1 + z2*v2`, `Pi f=0` and `||f||_L=q1`.

Define the self-adjoint multiplication operator `A v = cos(2*pi*y)*(v_2,v_1)`. The first-harmonic contribution to `2*dot(c0)` is `(4*pi/sqrt(L))*<g+f,A(g+f)>_L`. Its resolved part is `z^* C_primary z`, where `C_primary = (4*pi/sqrt(L))*M` and `M_ij = <v_i,A v_j>_L`. The real-basis convention in the verifier gives the same real matrix. For the mixed term, orthogonality gives `<f,A g>_L = <f,(I-Pi)A g>_L`. Cauchy–Schwarz followed by Young gives
```text
(8*pi/sqrt(L)) Re <f,A g>_L
  <= 2*eps3*q1^2 + (8*pi^2/(L*eps3))*||(I-Pi)A g||_L^2.
```
By Parseval on the two orthonormal profiles, `||(I-Pi)A g||_L^2 = ||A g||_L^2 - ||M z||^2`. The first squared norm yields the original trigonometric integral in `C`. The subtracted square changes `C` by `-C_primary^* C_primary/(2*eps3)`, which the code evaluates from the same interval integrals. The `f^2` term and the higher Fourier sectors retain their original bounds. This gives the same fixed-viscosity derivative estimate with the sharpened `C`. The mixed transport estimate below is sharpened separately. The other projected derivative bounds follow from the cited fixed-viscosity argument.

### Additional gradient trials for the first-harmonic remainder

This second certificate sharpens the mean-mode estimate once more and also sharpens the linear transport remainder in Zhang's cross-term proposition. The first-harmonic velocity remainder is divergence-free, satisfies the homogeneous wall conditions and is orthogonal to the two velocity modes. For every smooth scalar profile `chi(y)` the gradient of `chi(y) exp(i*alpha*x)` has profile `D chi = (i*alpha*chi, chi')`. Integration by parts gives `<f,D chi>_L=0`. The wall term vanishes from the normal velocity boundary condition. The same identity applies to each of the two resolved velocity profiles `v_j`. There is no boundary restriction on the trial scalar.

For a pair of complex vector fields `F_j`, let `M_ij=<v_i,F_j>_L`. Choose explicit scalar trials `chi_j` and set `P_j=D chi_j`. Then
```text
<f, sum_j z_j F_j>_L = <f, sum_j z_j (F_j - Pi F_j - P_j)>_L
```
and the Gram matrix for the residual fields on the right is
```text
G_res[i,j] = <F_i,F_j>_L - (M^* M)[i,j]
           + <P_i,P_j>_L - <P_i,F_j>_L - <F_i,P_j>_L.
```
The mixed products of `Pi F_i` and `P_j` vanish by the resolved modes' divergence-free boundary conditions. This identity holds for any choice of trial coefficients. There is no error from replacing an optimal pressure projection with the explicit trials.

- **Mean mode.** Take `F_j=A v_j` with `A=cos(2*pi*y)*swap` as above. The extra residual Gram correction from the last three terms has coefficient `8*pi^2/(L*eps3)` in `C`. The velocity-mode projection has already been subtracted in that estimate.
- **Linear transport.** The remainder in Zhang's cross-term proposition is the inner product of `f` with `sum_j z_sigma(j) F_j`, up to the factor 2 and a sign inside the real part, where `F_j = i*alpha*y*v_j` and `sigma` swaps the two active coordinates. Apply `2*q1*||sum_j z_sigma(j)(F_j - Pi F_j - P_j)||_L <= eps0*q1^2 + ||sum_j z_sigma(j)(F_j - Pi F_j - P_j)||_L^2/eps0`. This replaces Zhang's transport Gram matrix `Gam` by `G_res` before the coordinate swap. The transport projection inner products are computed by the same integrals as `T`.

Both sets of trial scalar profiles use sums of `i^n P_n(2y)` for `0 <= n <= 12` with embedded rational coefficients. Their derivatives and the unweighted or cosine-weighted inner products are enclosed by the same rational-polynomial and interval-moment routines as the original certificate. The reflection/conjugation parity of the profiles makes all the Gram terms real. The numerical least-squares search only supplied candidates for the trial coefficients. The verifier checks the resulting Gram inequality with the exact embedded rational trials.

### Sharpened viscosity monotonicity

For fixed `u`, the expression for `dV/dt` is affine in viscosity. Its slope is
```text
-J*(2E + 2*g0*c0 + g1) - 8*pi^2*g0*E*c0
    + 2*g2*Re(conj(delta1)*z2 + conj(z1)*delta2),
delta_j = -int grad u : conj(grad W_j).
```
The viscosity derivative of `c0` is exactly `-4*pi^2*c0` because its velocity mode is a Dirichlet sine eigenfunction. Removing that mode leaves an orthogonal remainder in both the energy and gradient inner products. Dirichlet Poincaré on the remainder gives `J >= 2*pi^2*(E + 3*c0^2)`. For `E>0`, put `t = c0^2/E` in `[0,1]`. The two terms linear in `c0`, after division by `J`, have sum at most
```text
2*g0*sqrt(E)*sqrt(t) * (1 + 2/(1+3*t)) <= 3*g0*sqrt(E).
```
For the last inequality, both sides of `2*sqrt(t)*(1+t) <= 1+3*t` are nonnegative, and the difference of the right and left squares is `(1-t)*(4*t^2+3*t+1)`. Completing the square gives `-2E + 3*g0*sqrt(E) <= (9/8)*g0^2`.

For the cross term, set `Z_j = ||grad W_j||_2^2 = L int |phi_j'' - alpha^2 phi_j|^2`. Integration by parts and Cauchy–Schwarz give `|delta_j| <= sqrt(J Z_j)`. Since `z_j` use the first streamwise sector only, Parseval and Poincaré give `|z1|^2+|z2|^2 <= J/[2(pi^2+alpha^2)]`. The entire cross term is at most `2*g2*J*sqrt((Z_1+Z_2)/[2(pi^2+alpha^2)])`. The code checks
```text
g1 >= (9/8)*g0^2 + 2*g2*sqrt((Z_1+Z_2)/[2(pi^2+alpha^2)]).
```
Thus the viscosity slope is nonpositive. This replaces Zhang's C5. Optimizing the Young constants in that earlier condition gives the coefficient `2` on `g0^2`. The sharper coefficient `9/8` here accounts jointly for the sine mode's diagonal dissipation and its contribution to the cubic term.

### Decay for all energy-space initial data

The coefficient check gives `c = g1 - g0^2 - g2 > 0`. Completing the square and using `|c0| <= sqrt(E)` gives `V >= c E`. The energy equality and the projected evolution equations for a two-dimensional Leray–Hopf solution give an absolutely continuous `V(t)` with `V' <= -r E^2` almost everywhere. The bound `E(t) <= V(0)/c` then gives `V <= K E` for some finite `K) depending on the initial energy. Hence `V' <= -(r/K^2)V^2` and `E(t) -> 0`. This is the global decay required in the problem.

## How the verifier treats errors and tails

1. **Infinite-dimensional energy bounds.** For the first and higher Fourier sectors, the code checks C2 and C3 from Zhang's preprint using the clamped integrated-Legendre basis `g_n''(y) = P_n(2y)`, `n >= 2`, with phases `i^n`. The `g_n` and their first derivatives vanish at both walls. The derivative and mass forms use exact rational band entries. Completeness follows by applying the Legendre expansion to the second derivative of an arbitrary clamped function, whose two lowest moments vanish. For the omitted indices `n>N`, the integrated-Legendre estimate `||G||_2^2 <= ||g||_2^2/[(2M-1)(2M+3)]` applies when `g` has only indices `>=M` and `G'=g` is the primitive vanishing at the left wall. Applying it once and twice, and bounding the production term by Cauchy–Schwarz, gives the code's lower bound `tau*sum |z_n|^2/(2n+1)` on the tail block. The Schur correction checks the full, infinite form using just the four coupling columns across the cutoff. The two positive-rank corrections in the first sector vanish on the required orthogonal complement. The code checks the `k=2` streamwise sector explicitly and concludes the bound for all `k>=3` from `1/2 - nu*((k*alpha)^2 + pi^2)`, using Poincaré and the production bound `|int u_1 u_2| <= E`. See the preprint's section “The spectral conditions”. [Zhang preprint](https://doi.org/10.5281/zenodo.24031059)
2. **Integrals and pointwise bound.** Monomial integrals without trigonometric weights are exact rational moments. Weighted moments use the Taylor series of the exponential on the half interval and symmetry on the other half. When the ratio of successive omitted absolute terms is below `1/2`, twice the first omitted absolute term bounds the remaining sum. Positive square roots, divisions, `pi` and the arithmetic involving these quantities use outward-rounded `mpmath.iv` enclosures. The bounds on `|a_j +/- i b_j|` use a first-order Taylor enclosure with a uniform second-derivative bound from the endpoint values of Legendre derivatives. On each interval the modulus of the affine part is bounded by the maximum at its two endpoints. Subdivision continues until every interval is covered or verification fails.
3. **Gram verification.** The stored (G) is symmetric and rational. Every polynomial coefficient of `P - m^T G m` is enclosed. Assigning each residual monomial coefficient to the first pair whose product gives that monomial produces a symmetric correction `dG`. A coefficient on an off-diagonal pair is divided equally between the two entries. The verified Frobenius bound `||dG||_F < mu` also bounds its operator norm. A directed-interval LDLᵀ factorization proves `G - mu I` positive definite. Therefore `P = m^T (G+dG) m >= 0` at every real `X`. Only proved inequalities allow the program to print an enclosure.

## Reproduction and provenance

Run `python3.12 -I run.py` with `mpmath==1.3.0` installed. It needs no network and the certificate is embedded. The SDP search used rotated energy modes and a symmetry-reduced Gram ansatz based on Zhang's construction scripts, with SciPy and CVXPY/Clarabel to find candidate data. Gaussian quadrature and a finite least-squares solve supplied candidate gradient trials. All polynomial and trigonometric integrals are verified independently of that search. The standalone verifier has no solver dependency. Its fixed-viscosity algebra and rational tail construction build on Zhang's MIT-licensed K1 checker, retaining the license in the source. Its arithmetic uses Python's `Fraction` and `mpmath.iv`. The sharper projection and viscosity estimates are proved above. A local Python 3.12.12 run reproduced the enclosure with mpmath 1.3.0, and a separate Arb-arithmetic run accepted the same data. [Darrow, Carlson and Goluskin](https://arxiv.org/abs/2606.18232), [Zhang](https://doi.org/10.5281/zenodo.24031059)

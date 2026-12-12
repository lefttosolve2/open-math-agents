# Bounds on the two-electron critical nuclear charge

In the nonrelativistic infinite-nuclear-mass model, the enclosure is
\[
Z_c\in[32/49,\;91102822409/100000000000].
\]
The lower endpoint comes from a positive comparison function with an angle-dependent phase. The upper endpoint reproduces the exact variational certificate by [rpinho in PR #225787](https://github.com/lefttosolve2/open-math-agents/pull/225787).

## Lower bound

Scale the electron positions by \(Z\). The operator divided by \(Z^2\) becomes
\[
L_g=-\tfrac12(\Delta_1+\Delta_2)-1/r-1/s+g/u,\qquad g=1/Z
\]
with \(r=|x_1|\), \(s=|x_2|\), and \(u=|x_1-x_2|\). The scaled ionization threshold is \(-1/2\). For any smooth, strictly positive \(\phi\) off the collision sets and any smooth compactly supported \(\psi\) away from them, integration by parts gives
\[
\langle\psi,(L_g+1/2)\psi\rangle
=\tfrac12\int \phi^2|\nabla(\psi/\phi)|^2+
 \int \frac{(L_g+1/2)\phi}{\phi}|\psi|^2 .
\]
Such test functions are a form core. On compact support, smooth cutoffs removing an \(\epsilon\)-neighborhood of each of the three codimension-three collision sets have squared gradient integral \(O(\epsilon)\). This gives convergence in \(H^1\) for each smooth test function. Coulomb terms are infinitesimally form bounded on \(H^1\) by the three-dimensional Hardy inequality in the corresponding relative coordinate and Cauchy–Schwarz. Thus a nonnegative local energy \((L_g+1/2)\phi/\phi\) implies \(L_g\ge -1/2\). Increasing \(g\) preserves the inequality.

Write \(t=r+s\), \(v=rs/t^2\), and \(\mu=x_1\cdot x_2/(rs)\). Use \(\phi=\exp(-h)J(u)\), where
\[
\begin{aligned}
a&=(7.66865)^2,\quad \sigma=t^2(1-2v-1.85917v^2),\\
p&=1-0.98842v,\quad q=p-v,\qquad B=p(a+\sigma)^2,\\
A&=B-q\sigma(a+\sigma)
 +\big[pv^2(-0.28894+1.17407\mu-0.44869\mu^2)+0.21833q\big]a\sigma,\\
h&=tA/B,\qquad J(u)=N(u)/M(u),\\
N(u)&=1+(0.54876+0.08122)u+0.15232u^2,\qquad M(u)=1+0.08122u+0.04859u^2 .
\end{aligned}
\]
Here \(0<v\le1/4\) makes \(p\) and the factor multiplying \(t^2\) in \(\sigma\) strictly positive. Both correlation polynomials are positive for \(u\ge0\). The exponential is handled analytically by differentiation.

### The rational local energy

Define \(H=h_t\), \(F=h_v/t\), \(G=h_\mu/(t v^2)\), \(D=1-4v\), \(S=1-2v\), and \(P=SD\). Subscripts denote partial derivatives at independent \(t,v,\mu\). The chain rule gives
\[
\begin{aligned}
|\nabla h|^2 &=2H^2+2DHF+PF^2+(1-\mu^2)Sv^2G^2,\\
t\Delta h &=2t H_t+2D H_v+P F_v+(-4+12v)F
 + S[(1-\mu^2)G_\mu-2\mu G]+2(H+DF)/v,\\
u\nabla h\cdot\nabla u &=t[(1-\mu)H-\mu DF-(1-\mu^2)SvG].
\end{aligned}
\]
The first two identities follow from \(\partial_r t=\partial_s t=1\), \(\partial_r v=(s/t-2v)/t\), \(\partial_s v=(r/t-2v)/t\), and the angular Laplacian \((1/r^2+1/s^2)[(1-\mu^2)\partial_{\mu\mu}-2\mu\partial_\mu]\). The last uses \(u\,\partial_r u=r-s\mu\), \(u\,\partial_s u=s-r\mu\), and \(u\,\partial_\mu u=-rs\). Here \(\nabla,\Delta\) act on both electrons.

Set \(K=N'M-NM'\) and \(K'=N''M-NM''\), with primes in \(u\). Using \(|\nabla u|^2=2\) and \(\Delta u=4/u\), the local energy multiplied by \(u\) is
\[
g-\frac{u}{t}R
-\frac{u(K'M-2KM')+(2-u\nabla h\cdot\nabla u)KM}{M^2N},
\qquad
R=\tfrac{t}{2}(|\nabla h|^2-1-\Delta h)+1/v .
\]
The program represents \(H=U/B^2,\ F=W/B^2,\ G=C/B\). It builds the polynomial \(2B^4R\), checking exact divisibility by \(v\) of the numerator \(B^2-U-DW\) from the nuclear term. It also builds \(B^2u\nabla h\cdot\nabla u/t\).

### Polynomial certificate

Let \(\delta=|r-s|/t\), \(z=\delta+(1-\delta)w\), and \(w\in[0,1]\). Then \(z=u/t\), \(v=(1-\delta^2)/4\), and \(\mu=1-2w(z+\delta)/(1+\delta)\). This follows from the triangle inequalities and the cosine law. Substitute these variables and multiply the local energy expression by \(2B^4M^2N(1+\delta)^4\), which is positive throughout the physical domain. The result is the polynomial returned by the inequality function.

With \(t=8x/(1-x)\), multiply by \((1-x)^m\), where \(m\) is its degree in \(t\). This clears the last denominator and puts the test on the unit cube \((x,\delta,w)\). A monomial \(t^i\) becomes \(8^i x^i(1-x)^{m-i}\). The other dimensions use the Bernstein change of basis \(y^j=\sum_{i=j}^n[\binom{i}{j}/\binom{n}{j}]\,b_{n,i}(y)\). The tensor therefore represents the compactified polynomial up to a common positive integer scaling. Midpoint subdivision uses integer sums and powers of two to perform the de Casteljau transformation with common positive scaling. Each leaf is verified by checking every coefficient is nonnegative. The leaves cover the entire cube, including the limits of large radius and all angles.

For \(g=49/32\) the tensor has shape \((24,52,16)\), and the verification closes on 64 boxes at maximum depth 19. The form inequality and monotonicity give \(Z_c\ge32/49\).

## Upper bound

The trial coefficients and integral evaluation by rpinho come from revision 6b51d953d6c1ce559118b6daa62fedd23d13f066 of PR #225787. The adaptations are the combined entry point and endpoint reporting.

The trial function is a sum of symmetrized \(P_i(r,s,u)e^{-\alpha_i r-\beta_i s}\) over seven positive rational exponent pairs, with 498 polynomial terms. It belongs to \(H^1\) by local Lipschitz continuity and exponential decay of itself and its first derivatives. The radial-volume element is \(8\pi^2rsu\,dr\,ds\,du\) over \(|r-s|\le u\le r+s\). The common factor \(8\pi^2\) cancels in the energy quotient. For the kinetic form, derivatives in the three distances give dot products from the cosine law, whose denominators cancel against \(rsu\). The resulting monomial integrals are evaluated by integrating \(u\) first and then splitting at \(r=s\). The substitution \(r=s+x\) on one half gives polynomial times exponential integrals in two independent nonnegative variables. The other half exchanges \(r\) and \(s\). The identity \(\int_0^\infty x^j e^{-p x}\,dx=j!/p^{j+1}\) gives exact rational results.

The program checks a positive norm and an exact strict energy inequality \(T-ZV_{\rm nuc}+V_{ee}<-Z^2\|\Psi\|^2/2\) at \(Z=0.91102822409\). The Rayleigh–Ritz principle then gives the upper endpoint. The original PR gives the expanded integration formula.

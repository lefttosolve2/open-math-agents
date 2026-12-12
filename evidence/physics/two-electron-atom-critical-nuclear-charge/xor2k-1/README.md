# Exact Rational Variational Upper Bound on the Two-Electron Critical Nuclear Charge ($Z_c \le 0.911029$)

## Claim

$$Z_c \in \left[\frac{1}{2},\; \frac{911029}{1000000}\right] = [0.5,\; 0.911029].$$

This improves the official baseline upper bound ($0.9111$) by $7.1 \times 10^{-5}$, closing $98.9\%$ of the gap to the high-precision numerical value $Z_c \approx 0.911028224077$ (Estienne, Busuttil, Moini & Drake, *Phys. Rev. Lett.* 112, 173001, 2014).

---

## Proof & Error Analysis

### 1. Lower Bound ($Z_c \ge 1/2$)

By Lieb's bound on maximal negative ionization (E. H. Lieb, *Phys. Rev. A* **29**, 3018 (1984)), a nucleus of charge $Z$ binds at most $N < 2Z + 1$ electrons; for $N = 2$ this gives $Z_c \ge 1/2$.

### 2. Variational Upper Bound ($Z_c \le 911029/1000000$)

The nonrelativistic two-electron Hamiltonian with infinitely heavy nucleus in atomic units is
$$H_Z = -\frac{1}{2}(\Delta_1 + \Delta_2) - Z\left(\frac{1}{r_1} + \frac{1}{r_2}\right) + \frac{1}{r_{12}} \quad \text{on } L^2(\mathbb{R}^6),$$
with form domain $Q(H_Z) = H^1(\mathbb{R}^6)$ and quadratic form
$$q_Z(\psi) = \frac{1}{2} \int_{\mathbb{R}^6} \left(|\nabla_1 \psi|^2 + |\nabla_2 \psi|^2\right) dx_1\,dx_2 - Z \int_{\mathbb{R}^6} \left(\frac{1}{r_1} + \frac{1}{r_2}\right)|\psi|^2\,dx_1\,dx_2 + \int_{\mathbb{R}^6} \frac{1}{r_{12}}|\psi|^2\,dx_1\,dx_2.$$
By the HVZ theorem, $\inf \sigma_{\mathrm{ess}}(H_Z) = -Z^2/2$ (the one-electron hydrogenic ground-state energy). By the Rayleigh–Ritz variational principle, exhibiting a single nonzero $\psi \in H^1(\mathbb{R}^6)$ satisfying
$$q_Z(\psi) + \frac{Z^2}{2}\|\psi\|_{L^2(\mathbb{R}^6)}^2 < 0$$
proves $\inf \sigma(H_Z) < -Z^2/2$, hence $Z_c \le Z$.

### 3. Explicit Trial Function & Sobolev Regularity ($\psi \in H^1(\mathbb{R}^6)$)

We construct a real, spin-singlet (spatially symmetric) trial function $\psi = \sum_{u=1}^{160} c_u \phi_u$ with integer coefficients $c_u \in \mathbb{Z}$ and six dyadic split-shell Hylleraas exponent pairs $(\alpha, \beta)$ with $\alpha = 29/32$ and $\beta \in \{1/256, 1/64, 1/16, 3/16, 1/2, 7/8\}$:
$$\phi_{\alpha,\beta,i,j,k}(r_1, r_2, r_{12}) = e^{-\alpha r_1 - \beta r_2} r_1^i r_2^j r_{12}^k + e^{-\beta r_1 - \alpha r_2} r_1^j r_2^i r_{12}^k, \qquad i,j,k \in \mathbb{Z}_{\ge 0}.$$
Because $\alpha, \beta > 0$ and $i, j, k \ge 0$:
- Each $\phi_u$ is locally Lipschitz on $\mathbb{R}^6$, smooth away from the codimension-3 singular set $\{r_1 = 0\} \cup \{r_2 = 0\} \cup \{r_{12} = 0\}$, and decays exponentially at infinity along with all first weak partial derivatives.
- Therefore $\psi \in H^1(\mathbb{R}^6) = Q(H_Z)$, and we evaluate the Friedrichs quadratic form $q_Z(\psi)$ directly without any integration by parts.

### 4. Exact Reduction to Hylleraas $(r_1, r_2, r_{12})$ Coordinates

For any function of $(r_1, r_2, r_{12}) = (|x_1|, |x_2|, |x_1 - x_2|)$ alone, integrating out the three Euler angles gives the exact volume element
$$d^3 x_1\, d^3 x_2 = 8\pi^2\, r_1 r_2 r_{12}\, dr_1\, dr_2\, dr_{12}$$
over the domain $\Omega = \{(r_1, r_2, r_{12}) : r_1 \ge 0,\; r_2 \ge 0,\; |r_1 - r_2| \le r_{12} \le r_1 + r_2\}$. (The common positive constant $8\pi^2$ cancels out of the sign of $q_Z(\psi) + \frac{Z^2}{2}\|\psi\|^2$.)

By the chain rule on $\mathbb{R}^6 \setminus \{r_1 r_2 r_{12} = 0\}$, using $2 x_1 \cdot (x_1 - x_2) = r_1^2 + r_{12}^2 - r_2^2$ and $2 x_2 \cdot (x_2 - x_1) = r_2^2 + r_{12}^2 - r_1^2$:
$$\nabla_1 f \cdot \nabla_1 g = f_1 g_1 + f_{12} g_{12} + \frac{r_1^2 + r_{12}^2 - r_2^2}{2 r_1 r_{12}}(f_1 g_{12} + f_{12} g_1),$$
$$\nabla_2 f \cdot \nabla_2 g = f_2 g_2 + f_{12} g_{12} + \frac{r_2^2 + r_{12}^2 - r_1^2}{2 r_2 r_{12}}(f_2 g_{12} + f_{12} g_2).$$
Multiplying by $\frac{1}{2} r_1 r_2 r_{12}$ cancels every denominator identically:
- Overlap integrand: $r_1 r_2 r_{12}\, f g$
- Potential integrand: $\left(-Z(r_2 r_{12} + r_1 r_{12}) + r_1 r_2\right) f g$
- Kinetic integrand: $\frac{1}{2} r_1 r_2 r_{12}(f_1 g_1 + f_2 g_2 + 2 f_{12} g_{12}) + \frac{1}{4} r_2(r_1^2 + r_{12}^2 - r_2^2)(f_1 g_{12} + f_{12} g_1) + \frac{1}{4} r_1(r_2^2 + r_{12}^2 - r_1^2)(f_2 g_{12} + f_{12} g_2)$.

### 5. Closed-Form Exact Rational Integrals (Zero Rounding Error)

Every term reduces to the elementary integral ($a, b \in \mathbb{Q}_{>0}$, $p, q, r \in \mathbb{Z}_{\ge 0}$):
$$J(a, b; p, q, r) = \int_0^\infty dr_1 \int_0^\infty dr_2 \int_{|r_1-r_2|}^{r_1+r_2} dr_{12}\, e^{-a r_1 - b r_2} r_1^p r_2^q r_{12}^r.$$
Integrating $r_{12}$ first gives $\frac{(r_1+r_2)^{M} - |r_1-r_2|^{M}}{M}$ with $M = r + 1$. Splitting into $r_1 \ge r_2$ and $r_2 \ge r_1$ and expanding the binomial difference:
$$J(a, b; p, q, r) = \sum_{\substack{1 \le j \le M \\ j \text{ odd}}} \frac{2}{M}\binom{M}{j} \Big(H(a, b; p + M - j, q + j) + H(b, a; q + M - j, p + j)\Big),$$
where substituting $r_1 = r_2 + x$ ($x \ge 0$) yields the exact finite sum
$$H(a, b; A, B) = \int_0^\infty dr_2 \int_{r_2}^\infty dr_1\, e^{-a r_1 - b r_2} r_1^A r_2^B = \sum_{m=0}^{A} \frac{A!\,(A - m + B)!}{(A - m)!\, a^{m+1}\, (a + b)^{A - m + B + 1}} \in \mathbb{Q}.$$

`run.py` evaluates `S_tot` and `H_tot` exclusively in Python's exact arbitrary-precision `fractions.Fraction` type (zero floating-point operations enter any comparison or assertion). It verifies:
1. Exact analytic self-checks on $1s^2$ ($S = 1/8$, $\langle 1/r_{12}\rangle / S = 5/8$, $\langle 1/r_1 + 1/r_2\rangle / S = 2$).
2. $S_{\mathrm{tot}} > 0$ (strictly positive norm) and $H_{\mathrm{tot}} + \frac{Z^2}{2} S_{\mathrm{tot}} < 0$ at $Z = 911029/1000000$ (exact Rayleigh quotient $E(\psi) \approx -0.41498692628 < -Z^2/2 \approx -0.41498691942$, exact margin $-6.859 \times 10^{-9}$).

### Error Analysis

There is **zero numerical or rounding error**: every exponent, coefficient, integral, sum, and final inequality check is performed in exact rational arithmetic (`fractions.Fraction`). The entire verification finishes in ~1.3 seconds on a single CPU core using < 30 MB RAM and only the Python standard library.

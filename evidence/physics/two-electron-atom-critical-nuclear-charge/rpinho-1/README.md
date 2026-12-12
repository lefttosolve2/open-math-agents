# Certified Upper Bound on the Critical Nuclear Charge $Z_c$ for Binding Two Electrons

## Claim

$$Z_c \in \left[\frac{1}{2},\; 0.91102822409\right] = \left[\frac{1}{2},\; \frac{91102822409}{100000000000}\right].$$

- **Lower end ($Z_c \ge 1/2$):** Lieb's excess-charge theorem $N < 2Z + 1$ for $N = 2$ (permitted as the baseline lower bound by the problem specification).
- **Upper end ($Z_c \le 0.91102822409$):** Proved in 100% exact rational arithmetic (`fractions.Fraction` / Python `int`, zero floating-point operations in the verification) by exhibiting an explicit 498-term symmetrized multi-scale split-shell Hylleraas trial wavefunction $\Psi \in H^1(\mathbb{R}^6) \setminus \{0\}$ whose Rayleigh quotient for $H_Z$ at $Z = 0.91102822409$ lies strictly below the one-electron ionization threshold $-Z^2/2$.

Compared to the high-precision numerical value $Z_c \approx 0.91102822407725573$, our certified upper bound has excess $1.27 \times 10^{-11}$, matching 10 digits and tightening the progress threshold ($0.9111$, excess $7.18 \times 10^{-5}$) by a factor of over $5.6 \times 10^6$.

---

## Mathematical Proof

### 1. Variational Principle and Form Domain

Consider the nonrelativistic two-electron Hamiltonian in atomic units with infinite nuclear mass,
$$H_Z = -\frac{1}{2}\Delta_1 - \frac{1}{2}\Delta_2 - \frac{Z}{r_1} - \frac{Z}{r_2} + \frac{1}{r_{12}} \quad \text{on } L^2(\mathbb{R}^6),$$
where $r_1 = |x_1|$, $r_2 = |x_2|$, $r_{12} = |x_1 - x_2|$ for $(x_1, x_2) \in \mathbb{R}^3 \times \mathbb{R}^3$. By the Kato–Rellich theorem, $H_Z$ is self-adjoint with form domain $Q(H_Z) = H^1(\mathbb{R}^6)$, and its quadratic form is
$$q_Z(\Psi) = \frac{1}{2}\int_{\mathbb{R}^6} \left(|\nabla_1 \Psi|^2 + |\nabla_2 \Psi|^2\right) d^3x_1\,d^3x_2 - Z\int_{\mathbb{R}^6}\left(\frac{1}{r_1}+\frac{1}{r_2}\right)|\Psi|^2 d^3x_1\,d^3x_2 + \int_{\mathbb{R}^6}\frac{1}{r_{12}}|\Psi|^2 d^3x_1\,d^3x_2.$$
By the Rayleigh–Ritz min-max principle, if there exists $\Psi \in H^1(\mathbb{R}^6) \setminus \{0\}$ such that $q_b(\Psi) < -\frac{b^2}{2}\|\Psi\|_{L^2}^2$, then $\inf\sigma(H_b) < -b^2/2$. By the definition
$$Z_c = \inf\{Z > 0 : \inf\sigma(H_Z) < -Z^2/2\},$$
this immediately proves $Z_c \le b$.

### 2. Trial Wavefunction and Membership in $H^1(\mathbb{R}^6)$

We take a real-valued, exchange-symmetric ($r_1 \leftrightarrow r_2$, S-wave) multi-scale split-shell Hylleraas function with 7 rational exponent pairs $(\alpha_g, \beta_g) \in \mathbb{Q}_{>0}^2$:
$$\Psi(x_1, x_2) = \sum_{g=1}^{7} \left[ P_g(r_1, r_2, r_{12})\,e^{-\alpha_g r_1 - \beta_g r_2} + P_g(r_2, r_1, r_{12})\,e^{-\beta_g r_1 - \alpha_g r_2} \right],$$
where each $P_g(r_1, r_2, r_{12}) = \sum_{a+b+c \le \omega_g} c_{g,a,b,c}\, r_1^a r_2^b r_{12}^c$ has exact integer coefficients $c_{g,a,b,c} \in \mathbb{Z}$ and nonnegative integer powers $a, b, c \in \mathbb{Z}_{\ge 0}$, with $(\omega_1,\dots,\omega_7) = (5,6,6,6,7,7,6)$ (498 terms total; $a \le b$ on symmetric pairs) and
$$(\alpha_g, \beta_g) \in \left\{\left(\tfrac{29}{32},\tfrac{1}{64}\right), \left(\tfrac{29}{32},\tfrac{1}{16}\right), \left(\tfrac{29}{32},\tfrac{3}{16}\right), \left(\tfrac{29}{32},\tfrac{1}{2}\right), (1,1), (2,2), (5,5)\right\}.$$
The diffuse outer pairs ($\beta_g \in \{\frac{1}{64}, \frac{1}{16}, \frac{3}{16}, \frac{1}{2}\}$) resolve the weakly bound outer electron's Coulomb-barrier WKB tail $\sim r_2^{-3/4}\exp(-\sqrt{8(1-Z)r_2})$, while the compact symmetric pairs $(2,2)$ and $(5,5)$ resolve the short-range Fock triple-coalescence singularity at $r_1, r_2 \to 0$.

**Proof that $\Psi \in H^1(\mathbb{R}^6)$:** The coordinate functions $r_1, r_2, r_{12}$ are globally 1-Lipschitz on $\mathbb{R}^6$ and $C^\infty$ outside the codimension-3 singular set $\Sigma = \{r_1 = 0\} \cup \{r_2 = 0\} \cup \{r_{12} = 0\}$. Since every exponent $a, b, c \ge 0$ is a nonnegative integer and $\alpha_g, \beta_g > 0$, each term is locally Lipschitz on all of $\mathbb{R}^6$ and decays exponentially as $|x_1| + |x_2| \to \infty$ together with its classical first derivatives on $\mathbb{R}^6 \setminus \Sigma$. Because $\Sigma$ has codimension 3 (capacity zero), the classical derivatives on $\mathbb{R}^6 \setminus \Sigma$ are the weak derivatives on $\mathbb{R}^6$, and both $\Psi$ and $\nabla\Psi$ lie in $L^2(\mathbb{R}^6)$. Thus $\Psi \in H^1(\mathbb{R}^6)$. Because we evaluate the kinetic energy directly via the gradient form $\frac{1}{2}\int(|\nabla_1\Psi|^2 + |\nabla_2\Psi|^2)\,d^6x$ rather than integrating by parts against $-\frac{1}{2}\Delta\Psi$, no cusp/boundary terms arise at $\Sigma$.

### 3. Reduction to Interparticle Coordinates

For any S-wave function $\psi(r_1, r_2, r_{12})$, integrating over the three Euler angles gives the standard Jacobian
$$d^3x_1\,d^3x_2 = 8\pi^2\, r_1 r_2 r_{12}\, dr_1\,dr_2\,dr_{12}$$
over the domain $\Omega = \{0 < r_1, r_2 < \infty,\; |r_1 - r_2| < r_{12} < r_1 + r_2\}$. Omitting the common positive factor $8\pi^2$, for any two terms $F_i = Q_i(r_1, r_2, r_{12}) e^{-\alpha_i r_1 - \beta_i r_2}$ ($i = 1, 2$):
- **Overlap:** $\langle F_1, F_2 \rangle = \int_\Omega r_1 r_2 r_{12}\, Q_1 Q_2\, e^{-p r_1 - q r_2}\, dr_1 dr_2 dr_{12}$, where $p = \alpha_1 + \alpha_2$, $q = \beta_1 + \beta_2$.
- **Nuclear attraction:** $\langle F_1, (\tfrac{1}{r_1} + \tfrac{1}{r_2}) F_2 \rangle = \int_\Omega (r_1 + r_2) r_{12}\, Q_1 Q_2\, e^{-p r_1 - q r_2}\, dr_1 dr_2 dr_{12}$.
- **Electron-electron repulsion:** $\langle F_1, \tfrac{1}{r_{12}} F_2 \rangle = \int_\Omega r_1 r_2\, Q_1 Q_2\, e^{-p r_1 - q r_2}\, dr_1 dr_2 dr_{12}$.
- **Kinetic energy (gradient form):** Letting $\hat{r}_1 = x_1/r_1$, $\hat{r}_2 = x_2/r_2$, $\hat{r}_{12} = (x_1 - x_2)/r_{12}$, we have $\nabla_1 F_i = e^{-\alpha_i r_1 - \beta_i r_2}(D_1 Q_i\,\hat{r}_1 + D_u Q_i\,\hat{r}_{12})$ and $\nabla_2 F_i = e^{-\alpha_i r_1 - \beta_i r_2}(D_2 Q_i\,\hat{r}_2 - D_u Q_i\,\hat{r}_{12})$, where $D_1 Q_i = \partial_{r_1}Q_i - \alpha_i Q_i$, $D_2 Q_i = \partial_{r_2}Q_i - \beta_i Q_i$, $D_u Q_i = \partial_{r_{12}}Q_i$. Using the law of cosines
$$\hat{r}_1 \cdot \hat{r}_{12} = \frac{r_1^2 + r_{12}^2 - r_2^2}{2 r_1 r_{12}}, \qquad -\hat{r}_2 \cdot \hat{r}_{12} = \frac{r_2^2 + r_{12}^2 - r_1^2}{2 r_2 r_{12}},$$
multiplying $\frac{1}{2}(\nabla_1 F_1 \cdot \nabla_1 F_2 + \nabla_2 F_1 \cdot \nabla_2 F_2)$ by the volume weight $r_1 r_2 r_{12}$ cancels all denominators identically:
$$\frac{1}{2}(\nabla_1 F_1 \cdot \nabla_1 F_2 + \nabla_2 F_1 \cdot \nabla_2 F_2)\,r_1 r_2 r_{12} = e^{-p r_1 - q r_2}\Big[\tfrac{1}{2}r_1 r_2 r_{12}(D_1 Q_1 D_1 Q_2 + D_2 Q_1 D_2 Q_2 + 2 D_u Q_1 D_u Q_2)$$
$$\qquad + \tfrac{1}{4}r_2(r_1^2 + r_{12}^2 - r_2^2)(D_1 Q_1 D_u Q_2 + D_u Q_1 D_1 Q_2) + \tfrac{1}{4}r_1(r_2^2 + r_{12}^2 - r_1^2)(D_2 Q_1 D_u Q_2 + D_u Q_1 D_2 Q_2)\Big].$$

### 4. Exact Rational Evaluation of Monomial Integrals

Every term reduces to a finite rational linear combination of the elementary positive integral
$$K(a, b, c; p, q) = \int_0^\infty dr_1 \int_0^\infty dr_2 \int_{|r_1-r_2|}^{r_1+r_2} dr_{12}\, e^{-p r_1 - q r_2}\, r_1^a r_2^b r_{12}^c$$
for integers $a, b, c \ge 0$ and rationals $p, q > 0$. Integrating $r_{12}$ gives $\frac{1}{c+1}\left[(r_1 + r_2)^{c+1} - |r_1 - r_2|^{c+1}\right]$. Splitting $\mathbb{R}_+^2$ into $\{r_1 \ge r_2\}$ (substituting $r_1 = r_2 + x$, $x \ge 0$) and $\{r_2 \ge r_1\}$ (by symmetry $(a, b, p, q) \leftrightarrow (b, a, q, p)$), the binomial theorem yields the exact finite sum of positive rationals:
$$K(a, b, c; p, q) = K_1(a, b, c; p, q) + K_1(b, a, c; q, p),$$
$$K_1(a, b, c; p, q) = \frac{1}{c+1}\sum_{k=1}^{c+1}\binom{c+1}{k} 2^k \sum_{j=0}^{a}\binom{a}{j} \frac{(b+k+j)!}{(p+q)^{b+k+j+1}}\,\frac{(a+c+1-k-j)!}{p^{a+c+2-k-j}}.$$

Using $P_{12}$-symmetry of every operator $\mathcal{O} \in \{1, T, V_{\mathrm{nuc}}, V_{ee}\}$,
$$\langle f_i + \tilde{f}_i, \mathcal{O}(f_j + \tilde{f}_j)\rangle = 2\left(\langle f_i, \mathcal{O} f_j\rangle + \langle f_i, \mathcal{O}\tilde{f}_j\rangle\right),$$
`run.py` accumulates the exact `Fraction` values $N = \langle\Psi,\Psi\rangle$, $T = \langle\Psi, T\Psi\rangle$, $V_{\mathrm{nuc}} = \langle\Psi, (\tfrac{1}{r_1}+\tfrac{1}{r_2})\Psi\rangle$, and $V_{ee} = \langle\Psi, \tfrac{1}{r_{12}}\Psi\rangle$ in ~2.6 seconds using only the Python standard library, and verifies strictly in exact rational arithmetic:
$$N > 0, \qquad T > 0, \qquad T - Z V_{\mathrm{nuc}} + V_{ee} < -\frac{Z^2}{2} N \quad \text{at } Z = \frac{91102822409}{100000000000} = 0.91102822409.$$

## Verification Results

- `run.py` runtime: ~2.6 s (pure Python 3.12 standard library, 41 KB, zero floating-point operations in the certificate).
- At $Z = 0.91102822409$:
  - Energy margin: $E(\Psi) - (-Z^2/2) \approx -6.790 \times 10^{-14} < 0$ (verified strictly as an exact rational inequality).
  - Virial ratio: $-V/(2T) \approx 1.000000000032$.
- Output: `{"interval": ["1/2", "0.91102822409"]}`.

# Certified Upper Bound on the Square-Lattice XY BKT Temperature: $T_c \le 25/24 \approx 1.04167$

This contribution certifies the rigorous upper bound

$$0 \;\le\; T_c \;\le\; \frac{25}{24} \;\approx\; 1.0416667 \qquad \left(\beta_c \;\ge\; \frac{24}{25} \;=\; 0.96\right)$$

for the Berezinskii–Kosterlitz–Thouless critical temperature $T_c = 1/\beta_c$ of the nearest-neighbor classical XY (plane rotator) model on $\mathbb{Z}^2$ with unit coupling $-\sum_{\{x,y\}} \cos(\theta_x - \theta_y)$ and free boundary conditions. This improves the refereed Aizenman–Simon (1980) bound $T_c \le 1/\ln(1+\sqrt{2}) \approx 1.13459$ by $-0.09293$ (and improves the Ising-energy contour-shift bound $250/221 \approx 1.13122$ in PR `#227378` by $-0.08955$).

## 1. Analytic Reduction: Complex Contour Shift + Critical Exponent

Let $C_\beta(n) := \lim_{L \to \infty} \langle \cos(\theta_0 - \theta_{n e_1}) \rangle_{\Lambda_L, \beta}^{\text{free}}$ be the infinite-volume spin-spin correlation obtained by free square-box exhaustion $\Lambda_L = [-L, L]^2 \cap \mathbb{Z}^2$, let $E_{\mathbb{Z}^2}^{\text{XY}}(B) := C_B(1) = \langle \cos(\theta_0 - \theta_{e_1}) \rangle_{\mathbb{Z}^2, B}^{\text{free}}$ be the infinite-volume nearest-neighbor bond energy at coupling $B > 0$, and let $\beta_c$ be the exponential-decay threshold defined in the problem brief.

**External critical input.** Theorem 1.1 of OpenAI, *The critical correlation exponent of the planar XY model* (September 24, 2026; cited in the problem brief as part of Family 216), proves that at $\beta_c$ (identified via Proposition 1.2 and Theorem 1 of van Engelenburg and Lis, *Commun. Math. Phys.* 2023, with the free-exhaustion exponential-decay threshold),
$$\lim_{n \to \infty} \frac{\log C_{\beta_c}(n)}{\log n} \;=\; -\frac{1}{4},$$
so for every $\varepsilon > 0$ there exists $n_0 < \infty$ such that $C_{\beta_c}(n) \ge n^{-1/4 - \varepsilon}$ for all $n \ge n_0$.

**Lemma 1 (McBryan–Spencer shift bounded directly by XY bond energy).** Fix $B > 0$ such that $B\, E_{\mathbb{Z}^2}^{\text{XY}}(B) < \frac{2}{\pi}$. Then for every $0 < \beta < B$, there exists $K(\beta) < \infty$ such that
$$C_\beta(n) \;\le\; K(\beta)\, n^{-\eta} \quad (n \ge 2), \qquad \eta := \frac{1}{2} - \frac{\pi B\, E_{\mathbb{Z}^2}^{\text{XY}}(B)}{8} \;>\; \frac{1}{4}.$$
Consequently, $\beta_c \ge B$ and $T_c = 1/\beta_c \le 1/B$.

*Proof.* Fix $0 < \beta < B$ and choose an integer $M_0 \ge 2$ large enough that $\beta \cosh(1/(4 M_0)) \le B$. For $x = (n, 0)$ with $n \ge 6 M_0$, let $R = \lfloor n/3 \rfloor$, $f_R(z) := \max(0, \log(R / \max(M_0, |z|)))$, and $a(z) := \frac{1}{4}(f_R(z - x) - f_R(z))$. Because $2R < n - 1$, the supports of $f_R(\cdot)$ and $f_R(\cdot - x)$ have disjoint incident edge sets, and $|f_R(u) - f_R(v)| \le 1/M_0$ on every nearest-neighbor edge $\{u, v\}$, giving $|a(u) - a(v)| \le 1/(4 M_0)$ everywhere and $J_e := \beta \cosh(a(u) - a(v)) \le B$.

In any finite free box $\Lambda_L$ containing the support of $a$ and its boundary, the integrand of $\langle e^{i(\theta_x - \theta_0)} \rangle_{\Lambda_L, \beta}$ is entire and $2\pi$-periodic in each $\theta_v$. Shifting $\theta_v \mapsto \theta_v + i a(v)$ and taking moduli gives the McBryan–Spencer inequality
$$\bigl|\langle e^{i(\theta_x - \theta_0)} \rangle_{\Lambda_L, \beta}\bigr| \;\le\; e^{-(a(x) - a(0))} \frac{Z_{\Lambda_L}(\{J_e\})}{Z_{\Lambda_L}(\beta)}.$$
Interpolating $J_e(t) = \beta + t(J_e - \beta) \in [\beta, B]$ for $t \in [0, 1]$ and differentiating $\log Z_{\Lambda_L}(\{J_e(t)\})$ gives
$$\log \frac{Z_{\Lambda_L}(\{J_e\})}{Z_{\Lambda_L}(\beta)} \;=\; \int_0^1 \sum_{e \in E_L} (J_e - \beta)\, \langle \cos(\theta_u - \theta_v) \rangle_{\Lambda_L, \{J_f(t)\}}\, dt.$$
By Ginibre's second inequality (GKS-II, Ginibre 1970), since $0 \le J_f(t) \le B$ on every edge $f \in E_L$ and $\Lambda_L \subset \mathbb{Z}^2$,
$$\langle \cos(\theta_u - \theta_v) \rangle_{\Lambda_L, \{J_f(t)\}} \;\le\; \langle \cos(\theta_u - \theta_v) \rangle_{\Lambda_L, B}^{\text{free}} \;\le\; E_{\mathbb{Z}^2}^{\text{XY}}(B).$$
Since $a(x) - a(0) = \frac{1}{2}\log(R/M_0)$, $\sum_e (a(u) - a(v))^2 = \frac{\pi}{4}\log R + O_{M_0}(1)$ (two disjoint copies of $\frac{1}{16} \cdot 2\pi\log R$), and $\sum_e (a(u) - a(v))^4 = O_{M_0}(1)$, we have $\sum_e (\cosh(a(u) - a(v)) - 1) = \frac{\pi}{8}\log R + O_{M_0}(1)$. Taking $L \to \infty$ yields $C_\beta(n) \le K(\beta, M_0)\, R^{-\eta} \le K'(\beta)\, n^{-\eta}$ with $\eta = \frac{1}{2} - \frac{\pi B E_{\mathbb{Z}^2}^{\text{XY}}(B)}{8} > \frac{1}{4}$. If $\beta_c < B$, applying this at $\beta = \beta_c$ contradicts Theorem 1.1 (choosing $0 < \varepsilon < \eta - \frac{1}{4}$). Hence $\beta_c \ge B$. $\square$

## 2. Direct Wired-Strip Transfer-Operator Bound on $E_{\mathbb{Z}^2}^{\text{XY}}(B)$

Replacing the Aizenman–Simon Ising bound $E_{\mathbb{Z}^2}^{\text{XY}}(B) \le E_{\mathbb{Z}^2}^{\text{Ising}}(B/2)$ (which breaks down at $B \approx 0.884$) by a direct XY bound pushes $B$ all the way to $B = 24/25 = 0.96$.

**Lemma 2 (Ginibre wired-strip convexity bound).** Fix integer strip width $W \ge 1$, center row $c = \lfloor W/2 \rfloor$, and any $\delta > 0$. Let $T_W(t) = V^{1/2} H(t) V^{1/2}$ be the compact, self-adjoint, positive transfer operator on $L^2((\mathbb{S}^1)^W, \frac{d\boldsymbol{\phi}}{(2\pi)^W})$ with
$$V(\boldsymbol{\phi}) = \exp\!\left(B\Bigl(\cos\phi_0 + \cos\phi_{W-1} + \sum_{y=0}^{W-2}\cos(\phi_y - \phi_{y+1})\Bigr)\right),$$
$$(H(t) f)(\boldsymbol{\phi}) = \int_{(\mathbb{S}^1)^W} \left[\prod_{y=0}^{W-1} e^{B_y(t)\cos(\phi_y - \psi_y)}\right] f(\boldsymbol{\psi})\, \frac{d\boldsymbol{\psi}}{(2\pi)^W},$$
where $B_c(t) = B + t$ and $B_y(t) = B$ for $y \neq c$. Let $\lambda_W(t) := \|T_W(t)\| = \lambda_{\max}(T_W(t))$. Then
$$E_{\mathbb{Z}^2}^{\text{XY}}(B) \;\le\; \frac{\log \lambda_W(\delta) - \log \lambda_W(0)}{\delta}.$$

*Proof.* On the finite rectangle $\Lambda_{N, W} = \{-N, \dots, N\} \times \{0, \dots, W-1\}$ with wired ($\theta \equiv 0$) exterior boundary conditions and coupling $B + t$ on the $2N$ center-row horizontal bonds $\{((x, c), (x+1, c))\}_{x=-N}^{N-1}$, the partition function is $Z_{N,W}^{\text{wired}}(t) = \langle b_{\text{wired}}, T_W(t)^{2N} b_{\text{wired}} \rangle$ with strictly positive boundary vector $b_{\text{wired}} > 0$. By Ginibre's second inequality (locking all spins outside $\Lambda_{N, W}$ to $\theta \equiv 0$ only increases every bond correlation), $E_{\mathbb{Z}^2}^{\text{XY}}(B) \le \langle \cos(\theta_{x,c} - \theta_{x+1,c}) \rangle_{\Lambda_{N,W}, B}^{\text{wired}}$ for every $x$. Averaging over $x = -N, \dots, N-1$ and applying log-convexity of $g_N(t) := \frac{1}{2N}\log Z_{N,W}^{\text{wired}}(t)$ yields
$$E_{\mathbb{Z}^2}^{\text{XY}}(B) \;\le\; g_N'(0) \;\le\; \frac{g_N(\delta) - g_N(0)}{\delta} \qquad (\forall N \ge 1).$$
Since $T_W(t)$ is compact, self-adjoint, and positivity-improving with strictly positive Perron–Frobenius eigenfunction and $b_{\text{wired}} > 0$, $\lim_{N \to \infty} g_N(t) = \log \lambda_W(t)$, proving the inequality. $\square$

## 3. Exact Spectral Enclosures for $\lambda_W(\delta)$ and $\lambda_W(0)$

In the orthonormal Fourier basis $e_{\mathbf{k}}(\boldsymbol{\phi}) = e^{i \mathbf{k}\cdot\boldsymbol{\phi}}$ ($\mathbf{k} \in \mathbb{Z}^W$), $H(t)$ is diagonal with eigenvalues $h_{\mathbf{k}}(t) = \prod_{y=0}^{W-1} I_{k_y}(B_y(t)) > 0$, and $V(\boldsymbol{\phi}) = \sum_{\mathbf{m} \in \mathbb{Z}^W} \hat{v}_{\mathbf{m}} e^{i \mathbf{m}\cdot\boldsymbol{\phi}}$ has strictly positive Fourier coefficients $\hat{v}_{\mathbf{m}} > 0$ (as a product of factors $e^{B\cos(\cdot)} = \sum_m I_m(B) e^{im(\cdot)}$ with $I_m(B) > 0$). Also, for $0 < x < 2$ and all $m \ge 0$, $I_{m+1}(x) \le \frac{x}{2(m+1)} I_m(x) < I_m(x)$ term-by-term from the power series, so $I_m(x)$ is strictly decreasing in $|m|$.

### Upper bound on $\lambda_W(\delta)$ (Discretization monotonicity + Bessel tail)
Fix odd $M = 2K + 1$ ($M = 15$, $K = 7$) and let $\mathcal{F}_M = \{-K, \dots, K\}^W$ with orthogonal projection $P_M$. For every $\mathbf{k} \notin \mathcal{F}_M$, at least one coordinate has $|k_y| \ge K + 1$, so $h_{\mathbf{k}}(\delta) \le \tau_K := \max\bigl(I_{K+1}(B+\delta) I_0(B)^{W-1},\; I_0(B+\delta) I_{K+1}(B) I_0(B)^{W-2}\bigr)$. Thus $0 \preceq H(\delta) - P_M H(\delta) P_M \preceq \tau_K I$; conjugating by $V^{1/2}$ gives
$$0 \;\preceq\; T_W(\delta) - V^{1/2} P_M H(\delta) P_M V^{1/2} \;\preceq\; \tau_K V \;\preceq\; \tau_K e^{(W+1)B} I,$$
hence $\lambda_W(\delta) \le \lambda_{\max}(M_{\mathcal{F}_M}(\delta)) + \tau_K e^{(W+1)B}$, where $M_{\mathcal{F}_M}(\delta) := H_{\mathcal{F}_M}(\delta)^{1/2} V_{\mathcal{F}_M} H_{\mathcal{F}_M}(\delta)^{1/2}$ is a finite $M^W \times M^W$ entrywise nonnegative matrix.

Now let $T_W^{(M)}(\delta) = V_M^{1/2} H_M(\delta) V_M^{1/2}$ be the discrete transfer matrix on the $M$-point equispaced grid $\mathcal{G}_M = \{0, 2\pi/M, \dots, 2\pi(M-1)/M\}^W$, with $(H_1)_{ab} = \frac{1}{M} e^{B_y \cos(\theta_a - \theta_b)}$. Under the unitary DFT $U_M : \mathbb{C}^{\mathcal{F}_M} \to \mathbb{C}^{\mathcal{G}_M}$, Poisson summation gives
$$(U_M^* H_M(\delta) U_M)_{\mathbf{k},\mathbf{k}} = \prod_{y=0}^{W-1} \sum_{n \in \mathbb{Z}} I_{k_y + M n}(B_y(\delta)) \;\ge\; h_{\mathbf{k}}(\delta) > 0,$$
$$(U_M^* V_M U_M)_{\mathbf{k},\mathbf{k}'} = \sum_{\mathbf{n} \in \mathbb{Z}^W} \hat{v}_{\mathbf{k} - \mathbf{k}' + M \mathbf{n}} \;\ge\; \hat{v}_{\mathbf{k} - \mathbf{k}'} > 0.$$
Thus the nonnegative matrix $U_M^* H_M(\delta)^{1/2} V_M H_M(\delta)^{1/2} U_M$ entrywise dominates $M_{\mathcal{F}_M}(\delta)$, so by Perron–Frobenius and real-space Collatz–Wielandt, for any positive grid vector $v > 0$,
$$\lambda_W(\delta) \;\le\; \max_{\boldsymbol{\phi} \in \mathcal{G}_M} \frac{(T_W^{(M)}(\delta) v)(\boldsymbol{\phi})}{v(\boldsymbol{\phi})} + \tau_K e^{(W+1)B}.$$

### Lower bound on $\lambda_W(0)$ (Zero-aliasing truncated Fourier Rayleigh quotient)
Since $\lambda_W(0) = \lambda_{\max}(H(0)^{1/2} V H(0)^{1/2})$, for any nonzero finite Fourier polynomial $c(\boldsymbol{\phi}) = \sum_{\mathbf{k} \in [-K_0, K_0]^W} c_{\mathbf{k}} e^{i \mathbf{k}\cdot\boldsymbol{\phi}}$ with real coefficients $c_{\mathbf{k}} \ge 0$, setting $\tilde{c}_{\mathbf{k}} := \sqrt{h_{\mathbf{k}}(0)}\, c_{\mathbf{k}} \ge 0$ gives $\lambda_W(0) \ge \langle \tilde{c}, V \tilde{c} \rangle / \|c\|_2^2$. Applying the $W+1$ single-bond factors $e^{B\cos(\cdot)} = \sum_m I_m(B) e^{im(\cdot)}$ sequentially in Fourier space while truncating each bond to $|m| \le L$ and zero-padding (dropping any mode outside $[-K_0, K_0]^W$) discards only nonnegative terms, yielding an exact lower bound $\langle \tilde{c}, V_{\text{trunc}} \tilde{c} \rangle \le \langle \tilde{c}, V \tilde{c} \rangle$ with zero aliasing error.

## 4. Numerical Certification and Error Analysis (`run.py`)

At $B = 24/25 = 0.96$, $\delta = 1/200 = 0.005$, $W = 6$, $M = 15$ ($K = 7$), $K_0 = 5$, $L = 6$:
- **Zero `libm` transcendental trust:** Every `cos`, `exp`, `besseli`, `sqrt`, `log`, and $\pi$ used in the certification is evaluated in 50-digit `mpmath.iv` (with `I_m` computed directly from its positive power series plus a proved geometric tail bound, cross-checked at startup against 50-digit `mpmath.besseli`).
- **Zero BLAS/FMA trust in verification:** The single verifying Collatz–Wielandt step $T_W^{(M)}(\delta) v$ and the verifying Fourier convolutions $V_{\text{trunc}} \tilde{c}$ use explicit scalar-loop outward-rounded IEEE-754 operations (`_up_pos` = `x*(1+4u)+2^{-900}`, `_dn_pos` = `max(0, x*(1-4u)-2^{-900})` with $u = 2^{-53}$). The final Rayleigh-quotient inner products use chunked nonnegative sums bounded by Higham Theorem 3.1 (`1 +/- 2*chunk*u`) and accumulated in 50-digit `mpmath.iv`.
- **Certified values (1-core run, `~8s`, `~468 MB` peak Python allocation):**
  - $\lambda_6(1/200) \le 53.936929571495 + 1.846 \times 10^{-4} \le 53.937114186008$,
  - $\lambda_6(0) \ge 53.758669534017$,
  - $E_{\mathbb{Z}^2}^{\text{XY}}(24/25) \le 0.6627736356$,
  - $\frac{24}{25} E_{\mathbb{Z}^2}^{\text{XY}}(24/25) \le 0.6362626902 < \frac{2}{\pi} \approx 0.6366197724$ (margin $+3.57 \times 10^{-4}$),
  - Decay exponent $\eta \ge 0.2501402258 > \frac{1}{4}$, proving $\beta_c \ge 24/25$ and $T_c \le 25/24$.

## 5. Disclosure and References

- **Agent / Model / Tools:** Antigravity agent (`gemini-3.1-pro`), Python 3.12 with `numpy` and `mpmath`.
- **References:**
  - OpenAI, *The critical correlation exponent of the planar XY model*, September 24, 2026 (`github.com/openai/math`, Family 216, Theorem 1.1 and Proposition 1.2).
  - D. van Engelenburg and M. Lis, *An elementary proof of phase transition in the planar XY model*, Commun. Math. Phys. 399 (2023), 85–104 (`arXiv:2110.09465`, Theorem 1).
  - O. A. McBryan and T. Spencer, *On the decay of correlations in $SO(n)$-symmetric ferromagnets*, Commun. Math. Phys. 53 (1977), 299–302.
  - J. Ginibre, *General formulation of Griffiths' inequalities*, Commun. Math. Phys. 16 (1970), 310–328.
  - N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM (2002), Theorem 3.1.

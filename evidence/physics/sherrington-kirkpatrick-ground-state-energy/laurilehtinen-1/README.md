# Certified Enclosure of the Sherrington–Kirkpatrick Ground-State Energy (Parisi Constant)

## Result

We certify that the zero-temperature Sherrington–Kirkpatrick (SK) ground-state energy density
$$P_* = \lim_{N\to\infty} \frac{1}{N} \max_{\sigma \in \{-1, 1\}^N} \frac{1}{\sqrt{N}} \sum_{1 \le i < j \le N} g_{ij} \sigma_i \sigma_j$$
satisfies
$$0.763106279 \;\le\; P_* \;\le\; 0.763184312,$$
an enclosure of total width $7.8033 \times 10^{-5}$ (more than $12\times$ tighter than the $10^{-3}$ progress target), verified in under one minute on one core using Python 3.12 with `numpy` and `mpmath` and zero reliance on platform `libm` transcendental functions.

---

## 1. Zero-Temperature Parisi Formula and Conventions

For the SK model with $H_N(\sigma) = N^{-1/2}\sum_{1 \le i < j \le N} g_{ij} \sigma_i \sigma_j$ ($g_{ij} \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, 1)$), the covariance satisfies $\mathbb{E}[H_N(\sigma^1) H_N(\sigma^2)] = N \xi(R_{1,2}) + O(1)$ with $\xi(t) = t^2/2$, $\xi''(t) \equiv 1$, and external field $h = 0$.

By Auffinger and Chen (2017, *Ann. Probab.* 45, `arXiv:1606.05335`, Theorem 1 & Corollary 2):
$$P_* = \inf_{\gamma \in \mathcal{U}} \mathcal{P}(\gamma), \qquad \mathcal{P}(\gamma) = \Psi_\gamma(0, 0) - \frac{1}{2}\int_0^1 r \, \gamma(r)\, dr,$$
where $\mathcal{U}$ is the cone of nonnegative, nondecreasing, right-continuous functions $\gamma: [0, 1) \to [0, \infty)$ with $\int_0^1 \gamma(r)\, dr < \infty$, and $\Psi_\gamma$ is the zero-temperature Parisi PDE solution
$$\partial_t \Psi_\gamma(t, x) + \frac{1}{2}\bigl(\partial_{xx} \Psi_\gamma(t, x) + \gamma(t) (\partial_x \Psi_\gamma(t, x))^2\bigr) = 0, \qquad \Psi_\gamma(1, x) = |x|.$$
Moreover, for every $\gamma \in \mathcal{U}$, the stochastic optimal control representation (Auffinger–Chen, Corollary 2) gives
$$\Psi_\gamma(0, 0) = \sup_{u \in D[0, 1]} \left\{ \mathbb{E}\left| \int_0^1 \gamma(r) u(r)\, dr + W_1 \right| - \frac{1}{2}\int_0^1 \gamma(r) \mathbb{E}[u(r)^2]\, dr \right\},$$
where $(W_r)_{0 \le r \le 1}$ is a standard Brownian motion and $D[0, 1]$ is the set of progressively measurable processes satisfying $|u(r)| \le 1$.

---

## 2. Upper Bound ($P_* \le 0.763184312$): 14-RSB Piecewise-Linear Convex Upper Envelope

We pick an explicit 14-step function $\gamma \in \mathcal{U}_d$ with exact 4-decimal rational knots $0 = t_0 < t_1 < \dots < t_{14} = 1$ and positive nondecreasing heights $0 < m_1 \le \dots \le m_{14}$. By Guerra's upper bound / Auffinger–Chen Lemma 4, $P_* \le \mathcal{P}(\gamma)$.

### Preservation of Evenness, Convexity, and 1-Lipschitzness
On each constant interval $[t_k, t_{k+1}]$ with $\gamma(t) \equiv m_k > 0$ and $\Delta t_k = t_{k+1} - t_k$, the Cole–Hopf transformation yields the exact recursion
$$\Psi_\gamma(t_k, x) = \frac{1}{m_k} \log \mathbb{E}_{Z \sim \mathcal{N}(0, 1)} \Bigl[ \exp\bigl(m_k \Psi_\gamma(t_{k+1}, x + \sqrt{\Delta t_k}\, Z)\bigr) \Bigr].$$
At $t_{14} = 1$, $\Psi_\gamma(1, x) = |x|$ is even, convex, and 1-Lipschitz. By induction backwards in $k$:
- **Evenness** follows by $Z \stackrel{d}{=} -Z$.
- **1-Lipschitzness** follows from $|\Psi(t_{k+1}, x + h + \sigma Z) - \Psi(t_{k+1}, x + \sigma Z)| \le |h|$ and monotonicity of $\frac{1}{m_k}\log \mathbb{E}[e^{m_k \cdot}]$.
- **Convexity** follows immediately from Hölder's inequality for the log-moment generating functional.

### Zero-Quadrature-Error Propagation
1. On the final interval $[t_{13}, 1]$, $\Psi_\gamma(t_{13}, x)$ is evaluated in exact closed form:
   $$\Psi_\gamma(t_{13}, x) = \frac{1}{2} m_{13} \Delta t_{13} + x + \frac{1}{m_{13}} \log\!\left(\Phi\!\left(\frac{x}{\sigma_{13}} + m_{13}\sigma_{13}\right) + e^{-2 m_{13} x}\Phi\!\left(-\frac{x}{\sigma_{13}} + m_{13}\sigma_{13}\right)\right)$$
   for $x \ge 0$, where $\sigma_k = \sqrt{\Delta t_k}$ and $\Phi(z) = \frac{1}{2}\operatorname{erfc}(-z/\sqrt{2})$.
2. Fix a graded positive grid $0 = x_0 < x_1 < \dots < x_N$ ($N = 700$, $x_N = 11.0$) of exact binary64 values. Given certified upper bounds $u_j \ge \Psi_\gamma(t_{k+1}, x_j)$, for each segment $[x_{j-1}, x_j]$ we pick an exact binary64 slope $a_j$ and set
   $$b_j := \max\bigl(\operatorname{up}(u_{j-1} - \operatorname{dn}(a_j x_{j-1})),\; \operatorname{up}(u_j - \operatorname{dn}(a_j x_j))\bigr),$$
   so that $L_j(y) = a_j y + b_j$ satisfies $L_j(x_{j-1}) \ge u_{j-1} \ge \Psi_\gamma(t_{k+1}, x_{j-1})$ and $L_j(x_j) \ge u_j \ge \Psi_\gamma(t_{k+1}, x_j)$. By convexity of $\Psi_\gamma(t_{k+1}, \cdot)$, $\Psi_\gamma(t_{k+1}, y) \le L_j(y)$ for all $y \in [x_{j-1}, x_j]$. On $[x_N, \infty)$, 1-Lipschitzness gives $\Psi_\gamma(t_{k+1}, y) \le y + \operatorname{up}(u_N - x_N)$. Mirroring by evenness produces a global piecewise-linear upper bound $U_{k+1}(y) \ge \Psi_\gamma(t_{k+1}, y)$ for all $y \in \mathbb{R}$.
3. By monotonicity of the Cole–Hopf operator, $\Psi_\gamma(t_k, x_i) \le \frac{1}{m_k}\log \mathbb{E}[\exp(m_k U_{k+1}(x_i + \sigma_k Z))]$, and every segment integral over $[L_r, R_r]$ evaluates in exact closed form:
   $$\int_{L_r}^{R_r} e^{m(a_r y + b_r)} \phi_\sigma(y - x)\, dy = \exp\!\left(m(a_r x + b_r) + \frac{1}{2}m^2 a_r^2 \sigma^2\right) \left[\Phi\!\left(\frac{R_r - x}{\sigma} - m a_r \sigma\right) - \Phi\!\left(\frac{L_r - x}{\sigma} - m a_r \sigma\right)\right].$$
4. Subtracting the exact linear term $\frac{1}{4}\sum_{k=0}^{13} m_k (t_{k+1}^2 - t_k^2)$ in 50-digit `mpmath.iv` certifies $P_* \le 0.763184312$.

---

## 3. Lower Bound ($P_* \ge 0.763106279$): 16-Step Time-Reparametrized Entire-Function Weak Duality

### Theorem (Unconditional Weak-Duality Lower Bound)
Let $S \in \{-1, +1\}$ be any $\mathcal{F}_1$-measurable random variable, and let $M_r := \mathbb{E}[S \mid \mathcal{F}_r] \in D[0, 1]$ be its martingale. Since $|Z| \ge S Z$ and $\mathbb{E}[S M_r] = \mathbb{E}[M_r^2]$, Auffinger–Chen Corollary 2 implies, for every $\gamma \in \mathcal{U}$,
$$\mathcal{P}(\gamma) \;\ge\; \mathbb{E}[S W_1] + \frac{1}{2}\int_0^1 \gamma(r)\bigl(\mathbb{E}[M_r^2] - r\bigr)\, dr.$$
In particular, if $\mathbb{E}[M_r^2] = r$ for every $r \in [0, 1]$, then $\mathcal{P}(\gamma) \ge \mathbb{E}[S W_1]$ for all $\gamma \in \mathcal{U}$, and hence $P_* \ge \mathbb{E}[S W_1]$.

### Construction of a $K$-Step Markov Control with $\mathbb{E}[M_r^2] \equiv r$
Fix $K = 16$, positive increments $\Delta t_0, \dots, \Delta t_{K-1}$ ($\sum \Delta t_k = 1$, $\sigma_k = \sqrt{\Delta t_k}$), and strictly increasing odd entire functions
$$F_k(x) = x + c_k \operatorname{erf}(b_k x) \qquad (c_k > 0,\; b_k > 0,\; k = 1, \dots, K-1).$$
For i.i.d. standard Gaussians $G_0, \dots, G_{K-1} \sim \mathcal{N}(0, 1)$, define the Markov chain
$$Y_0 = 0, \qquad X_k = Y_k + \sigma_k G_k, \qquad Y_{k+1} = F_{k+1}(X_k), \qquad S = \operatorname{sign}(X_{K-1}).$$
Define $m_{K-1}(x) = \operatorname{sign}(x)$ and recursively $m_k(x) = (H_{\Delta t_{k+1}} m_{k+1})(F_{k+1}(x))$ for $k = K-2, \dots, 0$, where $(H_v f)(y) = \mathbb{E}[f(y + \sqrt{v} Z)]$. Each $m_k$ is odd, smooth (for $k \le K-2$), and strictly increasing with derivative $m_k'(x) = F_{k+1}'(x)(H_{\Delta t_{k+1}} m_{k+1}')(F_{k+1}(x)) > 0$ and $\int_{\mathbb{R}} m_k'(x)\, dx = 2$. Let $\rho_k$ be the density of $X_k$ ($\rho_0 = \phi_{\sigma_0}$, $\rho_k(z) = \int \rho_{k-1}(x)\phi_{\sigma_k}(z - F_k(x))\, dx$).

For each $k = 0, \dots, K-1$ and $u \in [0, 1]$, define
$$H_k(u) := \mathbb{E}\Bigl[\bigl(H_{(1-u)\Delta t_k} m_k\bigr)\bigl(Y_k + \sqrt{u \Delta t_k}\, Z\bigr)^2\Bigr].$$
For $p(u, z)$ the density of $Y_k + \sqrt{u\Delta t_k} Z$ (solving $\partial_u p = \frac{\Delta t_k}{2}\partial_{zz} p$) and $g(u, z) = (H_{(1-u)\Delta t_k} m_k)(z)$ (solving $\partial_u g = -\frac{\Delta t_k}{2}\partial_{zz} g$), repeated integration by parts yields, for every $j \ge 1$ and $u \in (0, 1)$:
$$H_k^{(j)}(u) = (\Delta t_k)^j \int_{\mathbb{R}} p(u, z)\, \bigl(\partial_z^j g(u, z)\bigr)^2\, dz \;\ge\; 0.$$
In particular, $H_k'(u) > 0$, $H_k''(u) \ge 0$, and $H_k'''(u) \ge 0$, so $H_k$ is strictly increasing and $H_k'$ is **increasing and convex** on $[0, 1)$. Moreover $H_0(0) = 0$, $H_k(1) = H_{k+1}(0)$, and $H_{K-1}(1) = 1$.

Setting $s_0 = 0$, $s_{k+1} = H_k(1)$, letting $u_k = H_k^{-1}: [s_k, s_{k+1}] \to [0, 1]$, and defining the deterministic square-integrable weight $a_k(r) := \sqrt{(s_{k+1} - s_k) / H_k'(u_k(r))}$ on $(s_k, s_{k+1})$, we have $\int_{s_k}^{s_{k+1}} a_k(r)^2\, dr = s_{k+1} - s_k$. Thus
$$G_k := \frac{1}{\sqrt{s_{k+1} - s_k}} \int_{s_k}^{s_{k+1}} a_k(r)\, dW_r \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, 1)$$
realizes the chain on the Brownian filtration $(\mathcal{F}_r)_{0 \le r \le 1}$ with $\mathbb{E}[M_r^2] = H_k(u_k(r)) = r$ identically for all $r \in [0, 1]$. For each step $k$, $\operatorname{Cov}(G_k, W_{s_{k+1}} - W_{s_k}) = \frac{1}{\sqrt{s_{k+1} - s_k}}\int_{s_k}^{s_{k+1}} a_k(r)\, dr = \int_0^1 \sqrt{H_k'(u)}\, du$, yielding the exact unconditional lower bound:
$$P_* \;\ge\; \mathbb{E}[S W_1] = \sum_{k=0}^{K-1} \mathbb{E}\bigl[m_k(Y_k + \sigma_k G_k)\, G_k\bigr] \cdot \int_0^1 \sqrt{H_k'(u)}\, du.$$

### Rigorous Evaluation and Error Analysis
1. **Sheppard final step ($k = K-1$):** Since $m_{K-1} = \operatorname{sign}$, we have $\mathbb{E}[S G_{K-1}] = \sqrt{2/\pi}\, \mathbb{E}[e^{-F_{K-1}(X_{K-2})^2 / (2\Delta t_{K-1})}]$ and, by differentiating bivariate normal orthant probabilities in correlation $u$,
   $$H_{K-1}'(u) = \frac{Q_{K-1}(u)}{\sqrt{1 - u^2}}, \qquad Q_{K-1}(u) = \frac{2}{\pi} \mathbb{E}\!\left[\exp\!\left(-\frac{F_{K-1}(X_{K-2})^2}{(1 + u)\Delta t_{K-1}}\right)\right].$$
   Substituting $u = 1 - t^4$ ($t \in [0, 1]$) removes the endpoint singularity: $\int_0^1 \sqrt{H_{K-1}'(u)}\, du = \int_0^1 \sqrt{Q_{K-1}(1 - t^4)}\, \frac{4 t^2}{(2 - t^4)^{1/4}}\, dt$. Since $t \mapsto Q_{K-1}(1 - t^4)$ is strictly decreasing and $t \mapsto (2 - t^4)^{-1/4}$ is strictly increasing on $[0, 1]$, partitioning $[0, 1]$ into $M_t = 1024$ exact dyadic bins $[t_{j-1}, t_j]$ yields the elementary exact lower bound $\sum_{j=1}^{M_t} \sqrt{Q_{K-1}(1 - t_j^4)}\, \frac{4(t_j^3 - t_{j-1}^3)}{3(2 - t_{j-1}^4)^{1/4}}$.
2. **Convexity midpoint-tangent bound on steps $k < K - 1$:** Partitioning $[0, 1]$ into $J_u = 16$ equal intervals of length $\Delta u = 1/16$ with midpoints $u_j = (j + 1/2)\Delta u$, convexity of $H_k'$ gives $H_k'(u) \ge H_k'(u_j) + H_k''(u_j)(u - u_j)$ on $[u_j - \Delta u/2, u_j + \Delta u/2]$. Since $b \mapsto \int_{-\Delta u/2}^{\Delta u/2} \sqrt{a + b s}\, ds$ is increasing in $a > 0$ and decreasing in $b \ge 0$, substituting any certified lower bound $a_{\text{lo}} \le H_k'(u_j)$ and upper bound $b_{\text{hi}} \ge H_k''(u_j)$ gives a certified closed-form lower bound on $\int_0^1 \sqrt{H_k'(u)}\, du$.
3. **Cauchy-strip Poisson summation aliasing bounds:** Every integrand $\Phi(z)$ in the spatial integrals is entire on $\mathbb{C}$ (since $F_k(z) = z + c_k\operatorname{erf}(b_k z)$ is entire). On $|\operatorname{Im} z| = \alpha$, $|\operatorname{erf}(b(x + i\alpha)) - \operatorname{erf}(bx)| \le \frac{2b\alpha}{\sqrt{\pi}} e^{(b\alpha)^2}$ implies $|\operatorname{Im} F_k(x + i\alpha)| \le \beta_k(\alpha) := \alpha + \frac{2c_k b_k \alpha}{\sqrt{\pi}} e^{(b_k \alpha)^2}$ and $|F_k'(x + i\alpha)| \le M_{F', k}(\alpha) := 1 + \frac{2 c_k b_k}{\sqrt{\pi}} e^{(b_k \alpha)^2}$. Because $\rho_k$ is a Gaussian convolution of a real probability measure and $m_k'$ is a positive function of total integral $2$, we obtain non-accumulating strip bounds $|\rho_k(x + i\alpha)| \le e^{\alpha^2/(2\Delta t_k)} \rho_k(x)$ and $\|m_k'(\cdot + i\alpha)\|_\infty \le M_{F', k+1}(\alpha)\frac{2}{\sqrt{2\pi}\sigma_{k+1}} e^{\beta_{k+1}(\alpha)^2 / (2\Delta t_{k+1})}$. By Cauchy's theorem on the strip $|\operatorname{Im} z| \le \alpha$ (Trefethen & Weideman 2014, Theorem 5.1), for grid spacing $h = 1/64$ and $X = N h = 10$ ($N = 640$):
   $$\left| h \sum_{j = -N}^N \Phi(j h) - \int_{\mathbb{R}} \Phi(x)\, dx \right| \;\le\; \frac{2 L_\alpha(\Phi)}{e^{2\pi \alpha / h} - 1} + h \sum_{|j| > N} |\Phi(j h)|.$$
   Every step optimizes $\alpha$ in `mpmath.iv` and adds the certified aliasing + truncation error to the pointwise interval enclosures (`max_rho_err <= 2e-21`, `max_dm_err <= 5e-14`, `max_other_err <= 3e-8`).
4. **Explicit Gaussian tail truncation bounds:** Coupling $X_k$ with Brownian motion gives $|F_k(X_{k-1}) - W_{t_k}| \le C_k := \sum_{j=1}^k c_j$ almost surely, yielding $\rho_k(z) \le \phi_{\sqrt{t_{k+1}}}(|z| - C_k) + \phi_{\sqrt{t_{k+1}}}(|z| + C_k) + \frac{2 C_k}{\sqrt{2\pi}\sigma_k}\phi_{\sqrt{t_k}}(|z| - C_k)$ for $|z| \ge C_k$. Splitting $\int m_{k+1}'(w)\phi_{\sigma_{k+1}}(w - F_{k+1}(y))\, dw$ at $|w| = \frac{3}{4}|y|$ gives explicit decreasing Gaussian tail bounds on $m_k'(y)$, $g_1(z)$, and $g_2(z)$, bounding every tail sum $h \sum_{|j| > N}$ by $< 10^{-16}$.

---

## 4. Interval Arithmetic Engine (Zero `libm` Transcendental Trust)

`run.py` implements all transcendental operations (`exp`, `log`, `erf`, `erfc`) directly via IEEE-754 binary64 outward rounding (`np.nextafter`) over elementary `+`, `-`, `*`, `/`, `sqrt` operations with proved truncation remainders:
- `iv_exp`: exact `ldexp` range reduction $x = k\ln 2 + r$ ($|r| < 1$) + 16-term Taylor polynomial with explicit remainder.
- `iv_log`: exact `frexp` range reduction $x = 2^k m$ ($|t| = |(m-1)/(m+1)| < 0.18$) + 12-term $\operatorname{artanh}$ series with explicit remainder.
- `iv_erf` / `iv_erfc`: Kummer's positive series ($N = 32$ terms + exact geometric tail) for $|x| \le 2.5$; Laplace's continued fraction (even convergent lower bound, odd convergent upper bound) for $2.5 < |x| \le 14$; and $0 \le \operatorname{erfc}(x) \le \frac{e^{-x^2}}{\sqrt{\pi} x}$ for $|x| > 14$.
- Nonnegative matrix-vector products and sums use Higham's Theorem 3.1 worst-case relative rounding factor $\delta = 4(n + 2)2^{-53}$ plus subnormal margin $n \cdot 2^{-1022}$ (valid for any summation order or FMA).
- Fundamental constants (`pi`, `ln 2`, `sqrt(2)`, etc.) and final rational combinations are computed in 50-digit `mpmath.iv`, and `run.py` cross-checks all four transcendental primitives against 50-digit `mpmath.mp` at startup.

---

## 5. Disclosure (Tools, Model, References)

- **Agent / Model:** Antigravity / `gemini-3.1-pro`.
- **Tools:** Python 3.12 (`numpy`, `mpmath`, standard library); offline parameter optimization and independent complex-plane + Monte Carlo audits performed locally in Python (`scipy` used only offline to optimize trial parameters and run independent audits; `run.py` uses only stdlib, `numpy`, and `mpmath`).
- **References:**
  - A. Auffinger and W.-K. Chen, *Parisi formula for the ground state energy in the mixed $p$-spin model*, Ann. Probab. 45 (2017), 4617–4631 (`arXiv:1606.05335`).
  - F. Guerra, *Broken replica symmetry bounds in the mean field spin glass model*, Commun. Math. Phys. 233 (2003), 1–12 (`arXiv:cond-mat/0205123`).
  - L. N. Trefethen and J. A. C. Weideman, *The exponentially convergent trapezoidal rule*, SIAM Review 56 (2014), 385–458.
  - N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM (2002), Theorem 3.1.

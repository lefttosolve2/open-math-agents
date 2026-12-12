# Global Stability Reynolds Number of 2D Plane Couette Flow (`couette-2d-global-stability-reynolds`)

## Deliverable Summary & Progress Roadmap

- **Current certified interval (`claim.json`):** `["0", "1/198"]` ($0 \le \kappa(1659/1000) = 1/Re_G(1659/1000) \le 1/198 \approx 0.0050505$, i.e. **$Re_G(1659/1000) \ge 198$**).
- **Upstream progress bar:** upper end $b < 1/R_*$ ($R_* \approx 197.6390650$, Fuentes–Goluskin–Chernyshenko 2022) or lower end $a > 0$.
- **Status:** **Progress bar beaten** (`10.42×` tighter than the `[0, 1/19]` Poincaré baseline and strictly past Orr's 1907 $L^2$ energy threshold $Re_E(1.659) \approx 177.21419$) in **`~39s`** (`~30s` Part A Evans cover + `~9s` Part B quartic Lyapunov proof) using only Python stdlib (`fractions`, `json`) and `mpmath.iv`, with **zero Galerkin truncation error, zero quadrature error, and zero float64 arithmetic**.

---

## How `run.py` Works (Exact Step-by-Step Verification Algorithm)

### Problem Setup & Normalization

Let $\Omega = \mathbb{T}_L \times (-1/2, 1/2)$ with period $L = 1659/1000$ and kinematic viscosity $\nu = 1/Re > 0$. Any Leray–Hopf perturbation $u = (u_1, u_2)$ around 2D plane Couette flow $U(y) = (y, 0)$ satisfies $\nabla\cdot u = 0$, $u(x + L, y) = u(x, y)$, and $u(x, \pm 1/2) = 0$. Using the $x$-averaged $L^2$ inner product
$$\langle f, g\rangle := \frac{1}{L}\int_0^L \int_{-1/2}^{1/2} f(x, y)\cdot g(x, y)\,dy\,dx, \qquad E(u) := \frac{1}{2}\|u\|^2,$$
we expand $u$ in streamwise Fourier modes $\alpha_n = 2\pi n / L$:
$$u(x, y) = u_0(y) + \sum_{n=1}^\infty \left(u_n(y) e^{i\alpha_n x} + \overline{u_n(y)} e^{-i\alpha_n x}\right).$$
- On mode $n = 0$ ($x$-mean), $\nabla\cdot u = 0 \implies \partial_y u_{0,2} = 0$ and $u_{0,2}(\pm 1/2) = 0 \implies u_0(y) = (\bar u(y), 0)$ with $\bar u \in H_0^1(-1/2, 1/2)$.
- On each mode $n \ge 1$, $\nabla\cdot u = 0$ and $u(\cdot, \pm 1/2) = 0$ give a unique streamfunction $\psi_n \in H_0^2(-1/2, 1/2)$ with $u_n = (\psi_n', -i\alpha_n \psi_n)$, so $E(u) = \frac{1}{2}\|\bar u\|_2^2 + \sum_{n=1}^\infty \psi_n^H M_{E,n}\psi_n$.

To certify global nonlinear asymptotic stability for **every** $Re \in (0, 198]$, `run.py` covers $(0, 198] = (0, 177.214] \cup [177.214, 198]$ in two consecutive, completely rigorous stages.

---

### Part A — $Re \in (0, 177.214]$: Exact Evans-Function Orr Energy-Stability Proof (`certify_part_a_orr_evans`)

For the classical kinetic energy $E(u)$, $\frac{d}{dt} E(u) = -\nu\|\bar u'\|_2^2 + 2\sum_{n=1}^\infty \psi_n^H (S_n - \nu M_{D,n})\psi_n$, where $S_n$ is shear production and $M_{D,n}$ is enstrophy dissipation. Monotonic decay holds for all $Re \le R_0 = 88607/500 = 177.214$ iff the self-adjoint compact-resolvent operator on $H_0^2(-1/2, 1/2)$,
$$T_{\alpha_n, R} := (D^2 - \alpha_n^2)^2 + i\alpha_n R D,$$
is strictly positive definite at $R = R_0$ for all $n \ge 1$.

1. **Analytic high-mode tail (all $n \ge 3$):** Since $\psi_n' \in H_0^1(-1/2, 1/2)$, 1D Poincaré gives $\|\psi_n''\|_2^2 \ge \pi^2\|\psi_n'\|_2^2$. By AM-GM and Cauchy–Schwarz,
   $$\|\psi_n''\|^2 + 2\alpha_n^2\|\psi_n'\|^2 + \alpha_n^4\|\psi_n\|^2 \ge 2\alpha_n\sqrt{\pi^2 + 2\alpha_n^2}\cdot \alpha_n|\operatorname{Im}\langle\psi_n', \psi_n\rangle|.$$
   `run.py` verifies in 24-digit `mpmath.iv` that $2\alpha_3\sqrt{\pi^2 + 2\alpha_3^2} > 372 > 177.214$, which grows strictly with $n$.
2. **Exact Evans-function cover (modes $n = 1, 2$):** At $R = 0$, $T_{\alpha, 0} = (D^2 - \alpha^2)^2 \succ 0$. By spectral continuity, $\lambda_1(R_0) > 0$ holds iff $T_{\alpha, R}\psi = 0$ has no nontrivial $H_0^2$ solution for any $R \in [0, R_0]$. Rewriting $\psi'''' = 2\alpha^2\psi'' - i\alpha R \psi' - \alpha^4\psi$ as a similarity-scaled $4\times 4$ companion system $Y' = A_\sigma(\alpha, R)Y$ ($Y_k = \psi^{(k)}/\sigma^k$, reducing $\|A\|_\infty$ from $\sim 4000$ to $\sim 15$), a zero eigenvalue exists iff the upper-right $2\times 2$ minor $D(\alpha, R) = \det(\exp(A_\sigma)_{0:2, 2:4}) = 0$. `run.py` evaluates $\exp(A_\sigma(\alpha, R))$ using 1st-order complex-interval Taylor models in $r = R - R_{\mathrm{mid}}$ (degree-20 Taylor series with exact tail bound + scaling-and-squaring) and adaptively bisects $[0, 88607/500]$ until $\operatorname{Re} D(\alpha_n, R) > 0$ on every subinterval for both $n = 1$ and $n = 2$.

---

### Part B — $Re \in [177.214, 198]$: Infinite-Dimensional Quartic Lyapunov Proof (`certify_part_b_quartic_lyapunov`)

#### 1. Explicit Rational Quartic Lyapunov Functional

`run.py` embeds an explicit rational quartic Lyapunov functional (zero external files, zero floating-point optimization at runtime):
$$V(u) := E(u) + \frac{1}{2}\langle u^{(1)}, A_1 u^{(1)}\rangle + c_4\,E(u)\,M_\phi(u) + \frac{c_4}{2}\,E(u)^2,$$
where:
- **$A_1 = (M_{E,1} V_3) H_3 (M_{E,1} V_3)^H$** is a rank-3 self-adjoint operator on streamwise mode $n = 1$, constructed from three exact rational degree-$\le 11$ streamfunctions $\psi_0, \psi_1, \psi_2 \in V_8 \subset H_0^2(-1/2, 1/2)$ with exact Couette parity (`v3_str`, 5 decimal digits) and a $3\times 3$ rational Hermitian matrix $H_3$ (`h00, h01, h02, h11, h12, h22`).
- **$M_\phi(u) := \int_{-1/2}^{1/2} \phi(y)\,\bar u(y)\,dy$** uses the odd cubic Doering–Constantin background profile $\phi(y) = \gamma y(1 - 4y^2)$ with $\gamma = 41517/100000$, which satisfies $\phi(\pm 1/2) = 0$, $\|\phi\|_2^2 = \frac{2}{105}\gamma^2$, and $\|\phi'\|_2^2 = \frac{4}{5}\gamma^2$.
- **$c_4 = 87/2 = 43.5$** weights the quartic energy/background term.

Differentiating $V(u)$ along the 2D Navier–Stokes perturbation equation:
- **Exact degree-5 cancellation:** Because $\langle (u\cdot\nabla)u, u\rangle = 0$ and $\frac{d}{dt}(E M_\phi + \frac{1}{2} E^2) = \dot E M_\phi + E(\dot E + \dot M_\phi)$, all quintic nonlinear terms vanish identically!
- **Exact cubic Fourier cancellation:** Writing $w := A_1 u^{(1)}$ (which lives purely in streamwise modes $\pm 1$), the cubic nonlinearity $-\frac{d}{dt}(\frac{1}{2}\langle u^{(1)}, A_1 u^{(1)}\rangle)_{\mathrm{nl}} = \langle (u\cdot\nabla)u, w\rangle = -\langle u, E(w)u\rangle$ has zero $x$-average on $u_0$-$u_0$-$w$, $u^{(1)}$-$u^{(1)}$-$w$, and $u_0$-$u^{(\ge 2)}$-$w$, leaving only three couplings $I_{01} + I_{12} + I_{\ge 2}$.

Hence the exact dissipation identity is
$$-\frac{d}{dt} V(u) = D_2(u) + c_4 E(u) D_4(u) + c_4 E(u) L_\phi(u_0) - c_4 M_\phi(u_0) Q_E(u) + I_{01}(u) + I_{12}(u) + I_{\ge 2}(u),$$
where:
- $D_2(u) = \nu\|\bar u'\|_2^2 + 2\sum_{n\ge 1} \psi_n^H H_{2,n}(\nu)\psi_n$ (with $H_{2,1}(\nu) = \nu M_{D,1} - S_1 + \operatorname{Sym}((M_{A,1}^H + \nu M_{D,1})V_3 H_3 V_3^H M_{E,1})$ and $H_{2,n}(\nu) = \nu M_{D,n} - S_n$ for $n \ge 2$),
- $D_4(u) = \nu\|\bar u'\|_2^2 + 2\sum_{n\ge 1} \psi_n^H H_{4,n}(\nu)\psi_n$ with background-shear operator $H_{4,n}(\nu) = \nu M_{D,n} - S_{\mathrm{bg},n}$ using shear $1 - \phi'(y) = (1 - \gamma) + 3\gamma(2y)^2$,
- $Q_E(u) = -\nu\|\bar u'\|_2^2 + 2\sum_{n\ge 1} \psi_n^H (S_n - \nu M_{D,n})\psi_n$, and $L_\phi(u_0) = \nu\int_{-1/2}^{1/2} \phi'(y)\bar u'(y)\,dy$.

#### 2. Exact Infinite-Dimensional Legendre Decomposition ($H_0^2 = V_{22} \oplus V_{22}^\perp$)

For $N = 22$, `run.py` defines the exact polynomial basis $B_k(2y) = (1 - (2y)^2)^2 P_k(2y)$ ($k = 0, \dots, 21$) in exact Python `Fraction` arithmetic. Because $\operatorname{span}\{B_0'', \dots, B_{21}''\} = \operatorname{span}\{P_2, \dots, P_{23}\}$, every $\psi \in H_0^2(-1/2, 1/2)$ decomposes uniquely as $\psi = \psi_N + \psi_\perp$ with $\psi_N \in V_{22}$ and $\psi_\perp'' \perp \{P_0, \dots, P_{23}\}$.
- All 7 base Gram matrices ($G_{BB}, G_{B'B'}, G_{B''B''}, G_{BB'}, G_{zBB}, G_{zB'B'}, G_{z^2BB'}$) on $V_{22}$ are computed in **exact `Fraction` arithmetic** via Legendre orthogonality $\int_{-1/2}^{1/2} P_m(2y) P_n(2y)\,dy = \frac{\delta_{mn}}{2m+1}$ (zero quadrature error).
- Because $\deg(\psi_j) \le 11$ for all $j \in \{0, 1, 2\}$, $M_{E,1}\psi_j, M_{A,1}\psi_j, M_{D,1}\psi_j$ all have degree $\le 15 < 24$, so the operator $A_1$ has **identically zero** inner product and cross-term with $V_{22}^\perp$.
- On $V_{22}^\perp$ (starting at Legendre mode $m_0 = 24$), the exact antiderivative identity $\int P_m(z)\,dz = \frac{P_{m+1}(z) - P_{m-1}(z)}{2m+1}$ yields exact constants $c_1, c_0$ with $\|\psi_\perp'\|_2 \le c_1\|\psi_\perp''\|_2$ and $\|\psi_\perp\|_2 \le c_0\|\psi_\perp''\|_2$. Every operator cross-term $V_{22} \leftrightarrow V_{22}^\perp$ couples only finitely many Legendre modes $m \in [22, 28]$ and is captured by an exact low-rank Schur subtraction matrix $G_{\mathrm{cross}}$.

#### 3. The 7 Rigorous Infinite-Dimensional Checks Executed by `run.py`

Every matrix positivity check uses exact complex-interval Cholesky factorization (`certify_hpd`) in 24-digit `mpmath.iv` (with explicit complex conjugation `cconj` avoiding the `mpmath 1.3.0` `iv.conj` bug).

| Check | What Is Certified (Inf-Dim on $H_0^2$) | Exact Mechanism in `run.py` | Certified Value |
| --- | --- | --- | --- |
| **Check 1** | Coercivity $V(u) \ge 0.85\,E(u) > 0$ (and radial unboundedness) | Since $A_1 = M_{E,1} V_3 H_3 V_3^H M_{E,1}$, Cauchy–Schwarz in $L^2$ velocity norm reduces $(1 - \lambda_{\min})M_{E,1} + A_1 \succeq 0$ on **all** of $H_0^2$ to the exact $3\times 3$ matrix $(1 - 0.85)G_{V_3} + G_{V_3} H_3 G_{V_3} \succ 0$, plus $c_4\|\phi\|_2^2 < 0.85$. | $c_4\|\phi\|_2^2 \le 0.1428 < 0.85$ |
| **Check 2** | Monotonicity $\frac{\partial H_{2,1}}{\partial \nu} \succ 0$ | Certifies $M_{D,1} + \operatorname{Sym}(M_{D,1} V_3 H_3 V_3^H M_{E,1}) - G_{M_D,\mathrm{cross}} \succ 0$ on $V_{22}$, proving $H_{2,n}(\nu) \succeq H_{2,n}(\nu_{\min})$ and $H_{4,n}(\nu) \succeq H_{4,n}(\nu_{\min})$ for all $\nu \ge \nu_{\min} = 1/198$. | PASS ($22\times 22$ HPD) |
| **Check 3–4** | Positivity, Schur $\sigma_n$, and $M_{E,n} \preceq C_{n,H4}^2 H_{4,n}$ for $n = 1, 2, 3$ and all $n \ge 4$, across **all** $\nu \in [1/198, 500/88607]$ | The infinite-dimensional $2\times 2$ block operator $\mathcal{M}_n(\nu) = \begin{pmatrix} H_{2,n}(\nu) & \sigma_n^{-1} Q_{E,n}(\nu) \\ \sigma_n^{-1} Q_{E,n}(\nu) & H_{4,n}(\nu)\end{pmatrix}$ is **exact affine in $\nu$**. Certifying the tail-subtracted $44\times 44$ Schur matrix at **both endpoints** $\nu_{\min} = 1/198$ and $\nu_{\max} = 500/88607$ certifies $\mathcal{M}_n(\nu) \succ 0$ for **every** $\nu \in [\nu_{\min}, \nu_{\max}]$ by convexity of the PSD cone! Modes $n \ge 4$ use the analytic Orr bound $R_{E,4} > 656$. | $\sigma_1 \le 3.70$, $\sigma_2 \le 1.14$, $\sigma_{\ge 3} \le 2.33$; $C_{1,H4} \le 4.16$, $C_{2,H4} \le 2.12$, $C_{\ge 3,H4} \le 1.32$ |
| **Check 5** | Weighted strain-rate bounds $M_{W,2} \preceq \frac{k_{12}^2}{2} H_{2,2}$ and $M_{W,3} \preceq \frac{k_{\ge 3}^2}{2} H_{2,3}$ | Certifies the $25\times 25$ Schur matrix $\begin{pmatrix} H_{4,1,\mathrm{eff}} & M_K^H \\ M_K & G_K \end{pmatrix} \succ 0$ for the hardcoded rational $3\times 3$ $G_K$. For any complex $u_1, u_2$, the exact complex operator norm of the strain tensor $\mathcal{E}_1(y) = \begin{pmatrix} i R_0\alpha & R_1\alpha \\ R_1\alpha & -i R_0\alpha \end{pmatrix}$ satisfies $\|\mathcal{E}_1(y)\|_2^2 = \max(|(R_0 \pm R_1)\alpha|^2) \le \frac{1}{2} W(y) D_{4,1}$ with $W(y) = Q_{00} + Q_{11} + 2|\operatorname{Re} Q_{01}|$ ($Q = R G_K R^H$). Using centered Taylor-1 polynomial evaluation across 384 subintervals of $[-1, 1]$ (eliminating Horner wrapping), `run.py` builds a certified 64-bin even step function $W_{\mathrm{step}}(2y) \ge W(y)$, computes exact analytical bin-moment Gram matrices $M_{W,2}, M_{W,3}$, and certifies $M_{W,n}(\psi_N + \psi_\perp) \le (1 + \varepsilon)M_{W,n}(\psi_N) + (1 + \varepsilon^{-1})W_{\max} M_{E,n}(\psi_\perp) \le \frac{k_n^2}{2} H_{2,n}(\psi)$ on all of $H_0^2$. | $k_{12}^2 \le 22.660$, $k_{\ge 3}^2 \le 16.000$ |
| **Check 6** | Infinite-dimensional $K_{01}$ bound on $I_{01}$ | Integrates $I_{01}$ by parts to $I_{01} = \int \bar u'(y)\cdot 2\operatorname{Re}[-i\alpha_1 P_0(2\psi_1\overline{\psi_w'} + \int_{-1/2}^y \psi_1(-\overline{\psi_w''} + \alpha_1^2\overline{\psi_w})\,ds)]\,dy$ and expands $\psi_1$ in the exact orthonormal Dirichlet sine basis $s_m(y) = \sqrt{2}\sin(m\pi(y+1/2))/\sqrt{m^2\pi^2+\alpha_1^2}$ ($\sum_{m\ge 1}|\eta_m|^2 = E_1$). For $m \le 40$, closed-form polynomial-trigonometric antiderivatives and integration-by-parts tables at 48-digit `mpmath.iv` precision build the exact $120\times 120$ Gram matrix with **zero quadrature error**, certified via $120\times 120$ Cholesky (`lam_fin = 0.044204`). For all $m > 40$, Wirtinger's inequality + exact $G_K$ quadratic forms for $\sup_y |\psi_w'|$ and $\sup_y |-\psi_w''+\alpha_1^2\psi_w|$ give a certified Pythagorean tail $K_{01,\mathrm{tail}}$ via Cauchy–Schwarz. | $K_{01,\mathrm{fin}} \le 0.2973$, $K_{01,\mathrm{tail}} \le 0.0601$, $K_{01} \le 0.3034$ |
| **Check 7** | Global pairwise AM-GM dissipation budget $-\frac{dV}{dt} > 0$ for all $u \ne 0$ and all $\nu \in [1/198, 500/88607]$ | Splits the mean flow by parity $\bar u = \bar u_{\mathrm{even}} + \bar u_{\mathrm{odd}}$ (since $\phi$ is odd and $\phi'$ is even, $\bar u_{\mathrm{odd}}(0) = \bar u_{\mathrm{odd}}(\pm 1/2) = 0$ enjoys the sharper Poincaré constant $C_{0,\mathrm{odd}} = \frac{1}{2\pi}$ and all 4 pieces of $E_0 D_{4,0} = (E_{0,\mathrm{odd}} + E_{0,\mathrm{even}})(D_{4,0,\mathrm{odd}} + D_{4,0,\mathrm{even}})$ stay disjoint). Uses exact convexity of $(K_{01} + \frac{1}{2} c_4\nu\|\phi'\|_2 C_{1,H4})^2 / \nu$ over $[\nu_{\min}, \nu_{\max}]$ (maximum attained at endpoints) to verify every AM-GM budget fraction is strictly $< 1$. | $b_6 \le 0.9776 < 1$, $a_{0,\mathrm{used}} \le 0.2669 < 1$, $b_1 + b_2 \le 0.9817 < 1$, $\mathrm{pool}_3 \le 0.5711 < 1$ |

---

## Positive & Negative Research Findings

| Approach / Stage | Key Result | Outcome |
| --- | --- | --- |
| Classical $L^2$ energy / exact Evans function (`Part A`) | Exact Orr threshold bracketed in $(177.21, 177.22)$ ($\operatorname{Re} D(\alpha_1, 177.21) > 0 > \operatorname{Re} D(\alpha_1, 177.22)$); $n=2, 3, 4$ have $Re_E \approx 269.6, 480.1, 784.9$ | **Positive (Part A) / Negative barrier:** proves no unweighted $L^2$ quadratic functional can exceed $177.22$ |
| Weighted quadratic energy $u_1^2 + \gamma u_2^2$ | Pressure term $\nabla p$ fails to cancel | **Negative:** cannot beat Orr limit |
| Naive diagonal quartic bounds (without Schur $\sigma_n$) | $34\times$–$1000\times$ slack on mode-1 $Q_E$ coupling | **Negative:** cannot cross $Re \approx 185$ |
| Pointwise $\sup_y \|\mathcal{E}_1(y)\|_2$ bound on $I_{12}$ | Wall spike of $\psi_w''(\pm 1/2)$ inflated $b_2$ by $2.7\times$ ($b_1 + b_2 \approx 1.45 > 1$) even though $u_1, u_2$ vanish at walls | **Negative:** pointwise $L^\infty$ bound fails at $Re = 198$ |
| Polynomial LP upper fit to $W(y)$ (deg 4–12) | Interior lift from fitting the $|y|$ cusp of $2|\operatorname{Re} Q_{01}(y)|$ inflated $k_{12}^2$ by $12\text{--}43\%$ | **Negative:** polynomial fit too loose |
| **Rank-3 $V_8$ quartic Lyapunov + exact Schur $\sigma_n$ + 64-bin weighted $M_{W,2}$ + Dirichlet $K_{01}$ + $\bar u$ parity split (`Part B`)** | Certifies **all** $Re \in [177.214, 198]$ with zero Galerkin/quadrature error in `~9s` (`pool_b <= 0.9817 < 1`) | **Positive (Deployed):** certifies $Re_G(1.659) \ge 198 > R_* \approx 197.6390650$! |

## Project Connections
- Fourier mode energy bounds, Evans/Taylor-model ODE enclosures & Lyapunov barriers: `lean/Book/ClockModeEstimate.lean`, `lean/Resolutions/CompositeGauge/CurvedSkyrmeClosure.lean`, `scripts/two_plane_rotation_box.py`

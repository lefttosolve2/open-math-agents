# Certified Upper Bound for the Optimal Lieb–Oxford Constant: $C_{\mathrm{LO}} \in [1.4442,\, 1.532180]$

## Result

We establish the rigorous certified enclosure
$$1.4442 \le C_{\mathrm{LO}} \le 1.532180$$
for the optimal constant $C_{\mathrm{LO}}$ in the three-dimensional Lieb–Oxford inequality
$$\mathcal{E}_{\mathrm{indirect}}(\rho) := \inf_{\mathbb{P} \mapsto \rho} \mathbb{E}_{\mathbb{P}}\!\left[\sum_{1 \le a < b \le N} \frac{1}{|x_a - x_b|}\right] - D(\rho, \rho) \ge -C_{\mathrm{LO}} \int_{\mathbb{R}^3} \rho(x)^{4/3}\,dx,$$
valid for every non-negative density $\rho \in L^1(\mathbb{R}^3) \cap L^{4/3}(\mathbb{R}^3)$, where $D(f, g) = \frac{1}{2}\iint_{\mathbb{R}^3 \times \mathbb{R}^3} \frac{f(x)g(y)}{|x-y|}\,dx\,dy$.

- **Lower bound (`1.4442`):** Refereed uniform-electron-gas / Wigner-crystal lower bound of Lewin–Lieb–Seiringer (2022, *Inventiones Mathematicae* 229, 773–860; arXiv:2204.04191) and Cotar–Petrache (2019, *Adv. Math.* 344, 137–233), explicitly permitted as a refereed endpoint by the problem brief.
- **Upper bound (`1.532180`):** Independently derived from first principles and rigorously verified in [`run.py`](./run.py), tightening the published Lewin–Lieb–Seiringer bound (`1.5765` / `1.58`), the Ye Li (2026) Coulomb-covariance bound (`1.5342`), and the problem's stated progress target (`1.5338543774`).

---

## Analytic Reduction: Multi-Channel Coulomb Covariance + Non-Coulomb $L^2$ Overlap Cones

### 1. Local-Scale Smearing Identity (Lieb–Oxford 1981 / Lewin–Lieb–Seiringer 2022)

Fix a finite discrete radial probability measure $\mu = \sum_{i=1}^K p_i\,\sigma_{r_i}$ supported on concentric spheres of radii $0 < r_1 < \dots < r_K$ with weights $p_i \ge 0$, $\sum_{i=1}^K p_i = 1$, where $\sigma_r$ denotes the normalized uniform surface measure on $\partial B_r(0) \subset \mathbb{R}^3$. By standard density approximation it suffices to consider $\rho \in C_c^\infty(\mathbb{R}^3)$, $\rho \ge 0$. Fix a positive scale parameter $\alpha > 0$, define $\ell(x) := \alpha\,\rho(x)^{1/3}$, and assign to each point $x \in \mathbb{R}^3$ the rescaled probability measure $\mu_{\ell(x)}(\cdot - x)$ where $\mu_\ell(w) := \ell^3\mu(\ell w)$.

By the Onsager electrostatic lemma (Lieb–Oxford 1981; Lewin–Lieb–Seiringer 2022, Lemma 2.3), for every $N$-particle configuration $(x_1, \dots, x_N) \in \mathbb{R}^{3N}$ and every non-negative density $\rho$,
$$\sum_{1 \le a < b \le N} \frac{1}{|x_a - x_b|} - D(\rho, \rho) \ge -\sum_{a=1}^N \ell(x_a)\, D(\mu, \mu) - \Delta_{\mathrm{LO}}(\rho),$$
where the exact radial smearing error is
$$\Delta_{\mathrm{LO}}(\rho) := \frac{1}{2}\iint_{\mathbb{R}^3 \times \mathbb{R}^3} \frac{\rho(x)\rho(y)}{|x-y|} \left[1 - \iint \frac{|x-y|}{|x - y + w/\ell(x) - w'/\ell(y)|}\,d\mu(w)\,d\mu(w')\right] dx\,dy.$$
Introduce the dimensionless inverse separations
$$u(x, y) := \frac{1}{\ell(x)|x-y|}, \qquad v(x, y) := \frac{1}{\ell(y)|x-y|}.$$
By Newton's shell theorem, the mutual Coulomb energy of $\sigma_{r_i / \ell(x)}(x)$ and $\sigma_{r_j / \ell(y)}(y)$ is $|x-y|^{-1}\bigl(1 - G(r_i u, r_j v)\bigr)$, where
$$G(R, S) := \begin{cases} 0, & R + S \le 1, \\ \dfrac{(R + S - 1)^2}{4 R S}, & |R - S| < 1 < R + S, \\ 1 - \dfrac{1}{\max(R, S)}, & |R - S| \ge 1. \end{cases}$$
Hence
$$\Delta_{\mathrm{LO}}(\rho) = \frac{1}{2}\iint_{\mathbb{R}^3 \times \mathbb{R}^3} \frac{\rho(x)\rho(y)}{|x-y|} \sum_{i,j=1}^K p_i p_j\, G(r_i u, r_j v)\,dx\,dy,$$
and $D(\mu, \mu) = \sum_{i=1}^K \frac{p_i^2}{2 r_i} + \sum_{1 \le i < j \le K} \frac{p_i p_j}{r_j}$.

### 2. Three Positive-Definite Kernel Cones

We upper-bound $\Delta_{\mathrm{LO}}(\rho)$ by adding three explicitly non-negative quadratic functionals of $\rho$: a multi-channel zero-mass Coulomb-energy cone (Lewin–Lieb–Seiringer / Ye Li) together with **two new non-Coulomb $L^2$ ball-overlap cones** (scalar $S_0 \succeq 0$ and vector dipole $S_1 \succeq 0$):

1. **Multi-channel zero-mass Coulomb covariance ($Z \in \mathbb{R}^{K \times R_M}$, $\sum_{i=1}^K Z_{ik} = 0$ for all $k$):**
   For each channel $k = 1, \dots, R_M$, define the zero-net-charge signed density
   $$\eta_k(z) := \int_{\mathbb{R}^3} \rho(x) \sum_{i=1}^K Z_{ik}\,(\sigma_{r_i})_{\ell(x)}(z - x)\,dx.$$
   Since the 3D Coulomb kernel $1/|x|$ is positive definite ($\widehat{1/|x|}(\xi) = 4\pi/|\xi|^2 > 0$), $D(\eta_k, \eta_k) \ge 0$. Because $\sum_{i=1}^K Z_{ik} = 0$, the constant term $\sum_{i,j} Z_{ik} Z_{jk} = 0$ vanishes identically in Newton's shell formula, yielding
   $$\sum_{k=1}^{R_M} D(\eta_k, \eta_k) = \frac{1}{2}\iint_{\mathbb{R}^3 \times \mathbb{R}^3} \frac{\rho(x)\rho(y)}{|x-y|} \sum_{i,j=1}^K (Z Z^T)_{ij}\bigl(1 - G(r_i u, r_j v)\bigr)\,dx\,dy = -\frac{1}{2}\iint \frac{\rho(x)\rho(y)}{|x-y|} \sum_{i,j=1}^K (Z Z^T)_{ij}\,G(r_i u, r_j v)\,dx\,dy \ge 0.$$
   Setting $W := p p^T - Z Z^T$, we obtain $\Delta_{\mathrm{LO}}(\rho) \le \Delta_{\mathrm{LO}}(\rho) + \sum_{k=1}^{R_M} D(\eta_k, \eta_k) = \frac{1}{2}\iint \frac{\rho(x)\rho(y)}{|x-y|} \sum_{i,j} W_{ij} G(r_i u, r_j v)\,dx\,dy$.

2. **Scalar $L^2$ ball-overlap cone ($S_0 = C_0 C_0^T \succeq 0$, radii $0 < \tilde{r}_1 < \dots < \tilde{r}_{K_L}$):**
   For each channel $k = 1, \dots, R_0$, define the scalar field
   $$\zeta_{0,k}(w) := \int_{\mathbb{R}^3} \rho(x)\,\ell(x)^2 \sum_{i=1}^{K_L} (C_0)_{ik}\,\mathbf{1}_{|w - x| \le \tilde{r}_i / \ell(x)}\,dx.$$
   **Fubini integrability:** For any $\rho \in L^1(\mathbb{R}^3) \cap L^{4/3}(\mathbb{R}^3)$, $\rho \ge 0$, Tonelli's theorem on the non-negative integrand gives
   $$\int_{\mathbb{R}^3} \left(\int_{\mathbb{R}^3} \rho(x)\ell(x)^2\,\mathbf{1}_{|w - x| \le \tilde{r}_i/\ell(x)}\,dx\right)^2 dw \le \frac{4\pi}{3}\tilde{r}_i^3 \iint \rho(x)\rho(y)\,\ell(x)^2\ell(y)^2 \min\!\bigl(\ell(x)^{-3}, \ell(y)^{-3}\bigr)\,dx\,dy.$$
   Since $\ell(x)^2\ell(y)^2\min(\ell(x)^{-3}, \ell(y)^{-3}) \le \ell(x)^{1/2}\ell(y)^{1/2} = \alpha\,\rho(x)^{1/6}\rho(y)^{1/6}$, the right-hand side is bounded by $\frac{4\pi}{3}\tilde{r}_i^3 \alpha\left(\int \rho^{7/6}\,dx\right)^2 < \infty$ (by Hölder interpolation between $L^1$ and $L^{4/3}$). Thus $\zeta_{0,k} \in L^2(\mathbb{R}^3)$ and Fubini's theorem applies unconditionally. Rescaling $w = x + |x-y|\,\hat{w}$ gives $\mathrm{vol}(B_{\tilde{r}_i/\ell(x)}(x) \cap B_{\tilde{r}_j/\ell(y)}(y)) = |x-y|^3 V_0(\tilde{r}_i u, \tilde{r}_j v)$, and using $\ell(x)^2\ell(y)^2|x-y|^3 = |x-y|^{-1} u^{-2} v^{-2}$,
   $$J_0(\rho) := \frac{1}{2}\sum_{k=1}^{R_0}\int_{\mathbb{R}^3} \zeta_{0,k}(w)^2\,dw = \frac{1}{2}\iint_{\mathbb{R}^3 \times \mathbb{R}^3} \frac{\rho(x)\rho(y)}{|x-y|} \frac{1}{u^2 v^2}\sum_{i,j=1}^{K_L} (S_0)_{ij}\,V_0(\tilde{r}_i u, \tilde{r}_j v)\,dx\,dy \ge 0,$$
   where $V_0(R, S) = \mathrm{vol}(B_R(0) \cap B_S(e_1))$ has exact closed form
   $$V_0(R, S) = \begin{cases} 0, & R + S \le 1, \\ \dfrac{\pi}{12}(R + S - 1)^2\bigl(1 + 2(R + S) - 3(R - S)^2\bigr), & |R - S| < 1 < R + S, \\ \dfrac{4\pi}{3}\min(R, S)^3, & |R - S| \ge 1. \end{cases}$$

3. **Vector dipole $L^2$ ball-overlap cone ($S_1 = C_1 C_1^T \succeq 0$, radii $\tilde{r}_1, \dots, \tilde{r}_{K_L}$):**
   For each channel $k = 1, \dots, R_1$, define the $\mathbb{R}^3$-valued field
   $$\vec{\zeta}_{1,k}(w) := \int_{\mathbb{R}^3} \rho(x)\,\ell(x)^3 \sum_{i=1}^{K_L} (C_1)_{ik}\,(w - x)\,\mathbf{1}_{|w - x| \le \tilde{r}_i / \ell(x)}\,dx.$$
   On the support $|w - x| \le \tilde{r}_i / \ell(x)$, $|\ell(x)^3(w - x)| \le \tilde{r}_i \ell(x)^2$, so the exact same $L^1 \cap L^{4/3}$ Fubini bound holds unconditionally. Rescaling $w = x + |x-y|\,\hat{w}$ gives $\int_{B_{\tilde{r}_i/\ell(x)}(x)\cap B_{\tilde{r}_j/\ell(y)}(y)} (w-x)\cdot(w-y)\,dw = |x-y|^5 V_1(\tilde{r}_i u, \tilde{r}_j v)$ and $\ell(x)^3\ell(y)^3|x-y|^5 = |x-y|^{-1} u^{-3} v^{-3}$, hence
   $$J_1(\rho) := \frac{1}{2}\sum_{k=1}^{R_1}\int_{\mathbb{R}^3} |\vec{\zeta}_{1,k}(w)|^2\,dw = \frac{1}{2}\iint_{\mathbb{R}^3 \times \mathbb{R}^3} \frac{\rho(x)\rho(y)}{|x-y|} \frac{1}{u^3 v^3}\sum_{i,j=1}^{K_L} (S_1)_{ij}\,V_1(\tilde{r}_i u, \tilde{r}_j v)\,dx\,dy \ge 0,$$
   where $V_1(R, S) := \int_{B_R(0)\cap B_S(e_1)} w \cdot (w - e_1)\,dw$. Because $w \cdot (w - e_1) = |w - \frac{1}{2}e_1|^2 - \frac{1}{4}$ is strictly negative inside the central overlap lens, adding $J_1(\rho) \ge 0$ provides strong negative cancellation where $G(R, S)$ is positive, without any zero-charge constraint. Integrating in cylindrical coordinates around the axis $e_1$ yields the exact cancellation-free closed form
   $$V_1(R, S) = \begin{cases} 0, & R + S \le 1, \\ \mathrm{cap\_lens}(R, h_R) + \mathrm{cap\_lens}(S, h_S), & |R - S| < 1 < R + S, \\ \dfrac{4\pi}{5}\min(R, S)^5, & |R - S| \ge 1, \end{cases}$$
   where $h_R = \frac{1}{2}(R+S-1)(S-R+1)$, $h_S = \frac{1}{2}(R+S-1)(R-S+1)$, and
   $$\mathrm{cap\_lens}(A, h) := \pi h^2\left(A^2(A - 1) + A(1 - A)h + \frac{2A - 1}{4} h^2 - \frac{1}{10} h^3\right).$$

Adding all three non-negative functionals gives
$$\Delta_{\mathrm{LO}}(\rho) \le \Delta_{\mathrm{LO}}(\rho) + \sum_{k=1}^{R_M} D(\eta_k, \eta_k) + J_0(\rho) + J_1(\rho) = \frac{1}{2}\iint_{\mathbb{R}^3 \times \mathbb{R}^3} \frac{\rho(x)\rho(y)}{|x-y|}\,\Phi\bigl(u(x,y), v(x,y)\bigr)\,dx\,dy,$$
where
$$\Phi(u, v) := \sum_{i,j=1}^K W_{ij} G(r_i u, r_j v) + \frac{1}{u^2 v^2}\sum_{i,j=1}^{K_L} (S_0)_{ij} V_0(\tilde{r}_i u, \tilde{r}_j v) + \frac{1}{u^3 v^3}\sum_{i,j=1}^{K_L} (S_1)_{ij} V_1(\tilde{r}_i u, \tilde{r}_j v).$$

### 3. Reduction to a 2D Inequality and Optimization Over $\alpha > 0$

Suppose $h : (0, \infty) \to [0, \infty)$ is measurable and satisfies
$$\Phi(u, v) \le \frac{1}{2}\bigl(v^3 h(u) + u^3 h(v)\bigr) \qquad \forall\, (u, v) \in (0, \infty)^2.$$
By symmetry of the integrand in $(x, y)$ and $\rho(y) v(x, y)^3 = \alpha^{-3}|x-y|^{-3}$,
$$\Delta_{\mathrm{LO}}(\rho) \le \frac{1}{2}\int_{\mathbb{R}^3} \rho(x) \left(\int_{\mathbb{R}^3} \frac{h\bigl((\ell(x)|x-y|)^{-1}\bigr)}{\alpha^3 |x-y|^4}\,dy\right) dx.$$
Changing to spherical coordinates $r = |x-y| = (\ell(x) u)^{-1}$ ($4\pi r^2 dr / r^4 = 4\pi \ell(x)\,du$) gives
$$\Delta_{\mathrm{LO}}(\rho) \le \frac{2\pi A}{\alpha^2}\int_{\mathbb{R}^3} \rho(x)^{4/3}\,dx, \qquad A := \int_0^\infty h(u)\,du.$$
Hence $C_{\mathrm{LO}} \le \inf_{\alpha > 0}\left(\alpha D(\mu, \mu) + \frac{2\pi A}{\alpha^2}\right)$, whose unique minimum at $\alpha_* = (4\pi A / D)^{1/3}$ yields
$$C_{\mathrm{LO}}^3 \le \frac{27}{2}\,\pi\,A\,D(\mu, \mu)^2.$$

---

## Rigorous Verification on All of $(0, \infty)^2$

The certificate embedded in [`run.py`](./run.py) stores exact integer encodings of $K = 80$ Coulomb radii, $R_M = 28$ zero-sum Coulomb channels, $K_L = 24$ $L^2$ radii, $R_0 = 18$ scalar channels, $R_1 = 18$ dipole channels, and a $619$-node piecewise-linear control function $h(u)$ on $[u_0, u_N] = [5 \times 10^{-6},\, 20000]$, extended by $h(u) = H_{\mathrm{left}}$ on $(0, u_0]$ and $h(u) = P_{\mathrm{tail}}/u^3$ on $[u_N, \infty)$. By symmetry of $\Phi(u, v)$ and $\frac{1}{2}(v^3 h(u) + u^3 h(v))$, it suffices to verify $0 < u \le v$:

1. **Exact Rational Axioms & Machin $\pi$ Bounds:** Checked in exact `fractions.Fraction` arithmetic: $r_i, \tilde{r}_i, u_m$ strictly increasing and positive; $p_i \ge 0$, $\sum_i p_i = 1$; $\sum_i Z_{ik} = 0$ for all $k$; exact Machin alternating series bounds $\pi_{\mathrm{lo}} < \pi < \pi_{\mathrm{hi}}$ (width $< 10^{-34}$); exact $D(\mu, \mu)$; exact $A = H_{\mathrm{left}} u_0 + \sum_{m=0}^{N-2}\frac{h_m + h_{m+1}}{2}(u_{m+1} - u_m) + \frac{P_{\mathrm{tail}}}{2 u_N^2}$; and exact rational inequality $\frac{27}{2}\pi_{\mathrm{hi}} A D(\mu,\mu)^2 \le (1.532180)^3$.

2. **Domain 1 — Left Tail ($0 < u \le u_0$, all $v > 0$, exact `Fraction`):**
   Let $\delta := \max(r_K, \tilde{r}_{K_L}) u_0 \le 1/20$ (in fact $\delta = 5.3 \times 10^{-6}$). Every active term has $R + S > 1$, so $R \le \delta$ forces $S > 1 - \delta \ge 19/20$.
   - For Coulomb pairs: in Region 3b ($S \ge R+1$), $G(R, S) = 1 - 1/S \le \frac{27}{256} S^3$ (exact global maximum of $(1 - 1/S)/S^3$ at $S = 4/3$); in Region 2 ($|R-S| < 1 < R+S$), $R+S-1 < 2R$, so $G(R, S) < R/S \le \delta/(1-\delta) \le 1/19 < \frac{27}{256}(19/20)^3 < \frac{27}{256} S^3$.
   - For scalar $L^2$ pairs: $V_0(R, S) \le \frac{4\pi}{3} R^3$ and $1 < (\tilde{r}_j v)^5 / (1-\delta)^5$, hence $V_0/(u^2 v^2) \le \frac{4\pi}{3}\frac{u_0}{(1-\delta)^5}\tilde{r}_i^3\tilde{r}_j^5 v^3$.
   - For dipole $L^2$ pairs: since $B_R(0)\cap B_S(e_1) \subseteq B_R(0)$, $|w\cdot(w-e_1)| \le R(1+R) \le R(1+\delta)$, giving $|V_1| \le \frac{4\pi}{3} R^4(1+\delta)$ and $|V_1|/(u^3 v^3) \le \frac{4\pi}{3}\frac{u_0(1+\delta)}{(1-\delta)^6}\tilde{r}_i^4\tilde{r}_j^6 v^3$.
   Summing over positive $W_{ij}, (S_0)_{ij}$ and $|(S_1)_{ij}|$ gives $\Phi(u, v) \le \frac{1}{2} v^3 H_{\mathrm{left}} \le \frac{1}{2}(v^3 h(u) + u^3 h(v))$.

3. **Domain 2 — Right Tail ($v \ge u_N$, $u > u_0$, exact `Fraction`):**
   We verify $\tilde{r}_1 u_N \ge 3$ (in fact $\tilde{r}_1 u_N = 400$), so $S = \tilde{r}_j v \ge 3$ for every $j$.
   - $G(R, S) \le 1$ everywhere.
   - $V_0(R, S)/(u^2 v^2) \le \frac{4\pi}{3}\frac{\min(R, S)^3}{u^2 v^2} \le \frac{4\pi}{3}\frac{(R S)^{3/2}}{u^2 v^2} = \frac{4\pi}{3}\frac{(\tilde{r}_i\tilde{r}_j)^{3/2}}{\sqrt{u v}} \le \frac{4\pi}{3\sqrt{u v}}\frac{\tilde{r}_i^3 + \tilde{r}_j^3}{2}$.
   - **Exact $V_1$ lemma for $S \ge 3$:** If $|R - S| \ge 1$, $|V_1(R, S)| = \frac{4\pi}{5}\min(R,S)^5 < \frac{4\pi}{3}\min(R,S)^5$. If $|R - S| < 1$, then $R > S - 1 \ge 2$, so $M := \min(R, S) \ge 2$; by symmetry $w \mapsto e_1 - w$, assuming $R \le S$, $|V_1| \le \int_{B_R(0)} (|w|^2 + |w|)\,dw = \pi R^5(\frac{4}{5} + \frac{1}{R}) \le \frac{13}{10}\pi M^5 < \frac{4\pi}{3} M^5$. Hence $|V_1(R, S)|/(u^3 v^3) \le \frac{4\pi}{3}\frac{(R S)^{5/2}}{u^3 v^3} \le \frac{4\pi}{3\sqrt{u v}}\frac{\tilde{r}_i^5 + \tilde{r}_j^5}{2}$.
   Using exact integer square-root lower bounds (`math.isqrt`) for $\sqrt{u_m u_N}$:
   - For $u \ge u_{m_0}$ ($u_{m_0} = 6800$): $\Phi(u, v) \le P_{\mathrm{tail}}$; we check $h_m u_m^3 \ge P_{\mathrm{tail}}$ for all $m \ge m_0$. Because $P_{\mathrm{tail}}/u^3$ is strictly convex, the piecewise-linear $h(u)$ lies strictly above $P_{\mathrm{tail}}/u^3$ on all of $[u_{m_0}, u_N]$, and equals $P_{\mathrm{tail}}/u^3$ on $[u_N, \infty)$; by AM–GM, $\frac{1}{2}(v^3 h(u) + u^3 h(v)) \ge \frac{P_{\mathrm{tail}}}{2}((v/u)^3 + (u/v)^3) \ge P_{\mathrm{tail}} \ge \Phi(u, v)$.
   - For $u \in [u_m, u_{m+1}]$ with $m < m_0$: $\Phi(u, v) \le P_m$, and we check $\min(h_m, h_{m+1}) u_N^3 \ge 2 P_m$, giving $\frac{1}{2} v^3 h(u) \ge P_m \ge \Phi(u, v)$.

4. **Domain 3 — Interior Square $[u_0, u_N]^2$, $u \le v$ (Continuous $C^{1,1}$ Adaptive Box Certification):**
   Each kernel term is globally $C^{1,1}$ on $(0, \infty)^2$ with exact piecewise-smooth second derivatives:
   - $\partial_{RR} G(R, S) = \frac{(S-1)^2}{2 S R^3}$ on Region 2, $-\frac{2}{R^3}$ on Region 3a ($R > S+1$), and $0$ otherwise.
   - Writing $\psi_0(R, S) := V_0(R, S)/R^2$ and $\psi_1(R, S) := V_1(R, S)/R^3$, we have $\partial_{uu}(V_0/(u^2 v^2)) = \tilde{r}_i^4 v^{-2}\partial_{RR}\psi_0$ and $\partial_{uu}(V_1/(u^3 v^3)) = \tilde{r}_i^5 v^{-3}\partial_{RR}\psi_1$, where:
     - $\partial_{RR}\psi_0 = \frac{\pi}{2 R^4}\bigl((1-S)^3(1+3S) - R^4\bigr)$ on Region 2 (numerator strictly decreasing in both $R$ and $S$), $\frac{8\pi S^3}{R^4}$ on Region 3a, and $0$ otherwise.
     - $\partial_{RR}\psi_1 = \frac{\pi}{20 R^5} N_1(R, S)$ on Region 2 (where substituting $R = 1 + d$, $|d| \le S$, cancels constant and linear terms identically to yield explicit $O(S^2)$ upper/lower polynomial envelopes), $\frac{8\pi}{5}$ on Region 3b, $\frac{48\pi S^5}{5 R^5}$ on Region 3a, and $0$ otherwise.
   - On any sub-box $B = [u_a, u_b] \times [v_a, v_b]$ inside a single grid cell $[u_m, u_{m+1}] \times [u_n, u_{n+1}]$ (parameterized by exact IEEE-754 dyadic coordinates $t \in [0, 1]$, multiples of $2^{-d}$, ensuring zero partition gaps and zero linear-interpolation drift):
     1. **Tier 1 (Derivative-free monotonicity):** Upper-bound $G$, $V_0$ monotonically across $B$ and $|V_1| \le V_0 \min(R(1+R), S(1+S), R S)$; if below $\min_B \mathrm{RHS}$, $B$ passes immediately.
     2. **Tier 2 (Per-term Hybrid Peano + Range bound):** On any $C^{1,1}$ function $g$ on $B$, the bilinear interpolant $L[g]$ satisfies $g(u, v) - L[g](u, v) \le \frac{(u_b - u_a)^2}{8}\sup_B (-\partial_{uu} g)_+ + \frac{(v_b - v_a)^2}{8}\sup_B (-\partial_{vv} g)_+$, and simultaneously $g(u, v) - L[g](u, v) \le \sup_B g - \inf_B g$. Taking the **minimum of the Peano bound and the range bound term-by-term** over each $(i, j)$ pair, plus the exact RHS curvature remainder $\frac{(u_b - u_a)^2}{8}\sup_B \partial_{uu}\mathrm{RHS} + \frac{(v_b - v_a)^2}{8}\sup_B \partial_{vv}\mathrm{RHS}$ (since $\mathrm{RHS}(u, v) = \frac{1}{2}(v^3 h(u) + u^3 h(v))$ is convex on every grid cell as $h$ is affine on each cell!), bounds $\sup_B (\Phi - \mathrm{RHS}) \le \max_{\text{4 corners}}(\Phi - \mathrm{RHS}) + E_{\mathrm{hybrid}}(B) + R_{\mathrm{RHS}}(B)$. Boxes with positive upper bound are split anisotropically along exact dyadic midpoints until **zero boxes remain** (terminates cleanly at depth 7).

5. **Floating-Point Error Control & 30-Digit `mpmath.iv` Audit:**
   - Every matrix entry $W_{ij}, (S_0)_{ij}, (S_1)_{ij}$ is initialized directly from its exact `Fraction` value ($\le \frac{1}{2}\mathrm{ulp}$ conversion error, zero matrix-product cancellation).
   - Every box endpoint $(R_0, R_1, S_0, S_1)$ is inflated outward by $(1 \pm 10^{-14})$, inverse powers and step widths are padded outward by $(1 \pm 10^{-13})$, all hybrid Peano remainders are inflated by $(1 + 10^{-8})$, all RHS evaluations are deflated by $(1 - 10^{-13})$, and every corner evaluation of $\Phi(u, v)$ uses only algebraic operations (`+`, `-`, `*`, `/`, zero `libm` transcendental calls) with a conservative Higham rounding margin $5 \times 10^{-11}$ times the absolute-term sum (including Region-2 near-boundary floors).
   - Finally, `run.py` independently audits the **40 tightest grid corners** and **10 tightest deep leaf corners** using **30-digit outward-rounded `mpmath.iv` interval arithmetic** directly from the exact rational `Fraction` coefficients and exact dyadic coordinates.

---

## Reproducibility, Environment, and Disclosure

- **Execution:** `OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 -I run.py` (standard library + `numpy==2.2.6` + `mpmath==1.3.0`; no network access; prints progress to `stderr` and `{"interval": ["1.4442", "1.532180"]}` to `stdout`).
- **Model & tools disclosure:** Developed with Google Antigravity (`gemini-3.1-pro`). Offline optimization of the continuous parameters used Python (`numpy`, `scipy.optimize.linprog` / HiGHS, `cvxpy` / Clarabel); the submitted certificate and verifier `run.py` are completely self-contained and depend only on the Python standard library, `numpy`, and `mpmath`.
- **References:**
  - E. H. Lieb and S. Oxford, *Improved lower bound on the indirect Coulomb energy*, Int. J. Quantum Chem. 19, 427–439 (1981).
  - C. Cotar and M. Petrache, *Equality of the Jellium and Uniform Electron Gas next-order asymptotic terms for Coulomb and Riesz potentials*, Adv. Math. 344, 137–233 (2019).
  - M. Lewin, E. H. Lieb, and R. Seiringer, *Improved Lieb–Oxford bound on the indirect and exchange energies*, Invent. Math. 229, 773–860 (2022), arXiv:2204.04191.
  - Y. Li, *Sharpening the Lieb–Oxford bound via multi-channel Coulomb covariance* (2026).

# Certified Rigorous Enclosure of the Largest Lyapunov Exponent of the Classical Lorenz Attractor

## 1. Main Theorem (Computer-Assisted Proof)

Consider the classical Lorenz system at standard parameters $\sigma = 10$, $\rho = 28$, $\beta = 8/3$:
$$\dot{x} = 10(y - x), \qquad \dot{y} = 28x - y - xz, \qquad \dot{z} = xy - \frac{8}{3}z.$$
Let $\mu_{\mathrm{flow}}$ be the unique physical (SRB) probability measure supported on the singular-hyperbolic Lorenz attractor $\mathcal{A}$ (Tucker 2002), and let
$$\lambda_1 = \lim_{t \to \infty} \frac{1}{t} \log \|D\varphi_t(p)\|$$
be its largest Lyapunov exponent ($\mu_{\mathrm{flow}}$-a.e., and Lebesgue-a.e. in the basin of attraction).

**Theorem.** *The largest Lyapunov exponent $\lambda_1$ of the classical Lorenz attractor satisfies*
$$\lambda_1 \in [0.865646956,\; 0.948316066] \subset [0.865,\; 0.949].$$
In particular, this gives a certified rigorous enclosure of width $0.084 \le 0.1$ (program output width $0.082669$, centered at $\lambda_0 \approx 0.905217$, containing the standard numerical value $\lambda_1 \approx 0.90566$).

All mathematical inequalities in the proof chain are verified in a single self-contained script [`run.py`](run.py) using **only Python 3 stdlib and NumPy** (zero `scipy`, zero `ctypes`, zero network/process modules, and **zero trust in platform `libm` transcendentals**). Every floating-point arithmetic operation and elementary function ($\sqrt{\cdot}$, $\exp$, $\log$, $\tan$) uses outward-rounded IEEE-754 float64 interval arithmetic (`nextafter`-padded primitives plus certified rational/Taylor enclosures verified against exact `fractions.Fraction`). On a single CPU core, `python3 -I run.py` completes in ~317 s using ~115 MB peak RAM and prints `{"interval": ["0.865646956", "0.948316066"]}` on stdout.

---

## 2. Reduction from the 3D Lorenz Flow to the 2D Poincaré Return Map

### 2.1 Cross-Section, Symmetry Folding, and Exact Pythagorean Coordinates
Let $\Sigma = \{(x, y, z) \in \mathbb{R}^3 : z = 27\}$ with downward crossing condition $F_z(x, y, 27) = xy - 72 < 0$. The Lorenz ODE is exactly $\mathbb{Z}_2$-equivariant under the involution
$$\mathcal{S}(x, y, z) = (-x, -y, z).$$
On $\Sigma$, we introduce an exact rational orthonormal frame using the Pythagorean triple $44^2 + 117^2 = 125^2$:
$$s_\perp = \left(\frac{44}{125},\; \frac{117}{125}\right), \qquad e_s = \left(\frac{117}{125},\; -\frac{44}{125}\right), \qquad s = s_\perp \cdot (x, y), \qquad t = e_s \cdot (x, y).$$
Because $s_\perp, e_s$ have exact rational coordinates, the coordinate change $(x, y) \leftrightarrow (s, t)$ is enclosed in `run.py` via exact `Fraction` bounds (`_frac_to_iv`).

Let $t_0(s)$ be the explicit degree-13 polynomial constructed in Stage 0 (`design_candidate_ribbon`) approximating the attractor trace on $\Sigma$, and define the compact trapping ribbon
$$\mathcal{R} = \{(s, t) \in \Sigma : s \in [-9.75, 9.45],\; |t - t_0(s)| \le t_{\mathrm{pad}}\}, \qquad t_{\mathrm{pad}} = 0.003.$$
Let $\Gamma = W^s_{\mathrm{loc}}(\mathbf{0}) \cap \mathcal{R}$ be the transverse intersection of the local stable manifold of the origin $\mathbf{0}$ with $\mathcal{R}$ (located near $s_\Gamma \approx 0.056986$). Every trajectory starting at $p \in \mathcal{R} \setminus \Gamma$ descends to $z < 27$, passes into either the right wing ($x > 0$ at minimum $z$, $\mathrm{wing} = +1$) or the left wing ($x < 0$, $\mathrm{wing} = -1$), rises above $z = 27$, and makes a first transverse downward return $R(p) = \varphi_{\tau(p)}(p) \in \Sigma$ at return time $\tau(p) > 0$.

Using the $\mathbb{Z}_2$-symmetry $\mathcal{S}$, we define the **folded Poincaré return map**
$$R_+(p) = \begin{cases} R(p) & \text{if } \mathrm{wing}(p) = +1, \\ -R(p) & \text{if } \mathrm{wing}(p) = -1, \end{cases}$$
where $-(x, y) = (-x, -y)$ maps $(s, t) \mapsto (-s, -t)$ and negates tangent vectors on $\Sigma$. Since $D\mathcal{S}$ is an isometry commuting with $D\varphi_t$, the folded suspension flow over $(\mathcal{R}, R_+, \tau)$ has the exact same Lyapunov spectrum as the original 3D Lorenz flow.

### 2.2 Certified Trapping, Hyperbolic Cone Fields, and SRB Measure
Stages 1A, 1B, and 1C partition $\mathcal{R}$ into three certified regions covering all of $[-9.75, 9.45] \times [-t_{\mathrm{pad}}, +t_{\mathrm{pad}}]$:
1. **Core** $|s - s_\Gamma| \le \delta_{\mathrm{core}} = 0.0005$ (`certify_core_and_collar`): integrated to the lid $\{z = 5\}$ of the origin saddle cylinder $\mathcal{C}_{\mathrm{sad}} = \{|u| \le 0.5, |v| \le 0.15, 0 < z \le 5\}$ (`sigma_to_lid_c2`), analyzed analytically inside $\mathcal{C}_{\mathrm{sad}}$ via coupled Riccati/Ważewski bounds (`certify_saddle_cylinder`), and integrated from the exit wall $\{u = \pm 0.5\}$ back to $\Sigma$ (`exit_wall_to_sigma_c2`).
2. **Singular collar** $0.0005 \le |s - s_\Gamma| \le 0.30$ (`certify_core_and_collar`): 2-stage $C^2$ composition of `sigma_to_wall_c2` ($\Sigma \to \{u = \pm 0.5\}$) with a shared precomputed exit-wall $C^2$ tile table (`_build_exit_wall_table_c2`, 907 tiles; exact 2D rectangle coverage verified by `_verify_rect_covered`), yielding 1,093 certified 2D $C^2$ leaf boxes.
3. **Global bulk** $|s - s_\Gamma| \ge 0.30$ (`certify_bulk_c2`): direct flow-presubtracted $C^2$ Lohner-QR with step-by-step MVT variational tightening (`poincare_return_c2`), yielding 1,771 certified 2D $C^2$ leaf boxes.

On every box and across the core, `run.py` certifies:
- **Forward trapping:** $R_+(\mathcal{R} \setminus \Gamma) \subset \mathcal{R}$ strictly (`s1 in [-9.73, 9.43]`, $|t_1 - t_0(s_1)| \le t_{\mathrm{pad}}$), with strict downward transversality $F_z < 0$ on $\mathcal{R}$.
- **Forward-invariant unstable cone field** $\mathcal{C}^u(p) = \{(ds, dt) : |\angle((ds, dt), (1, t_0'(s)))| \le \alpha_u\}$ ($\alpha_u = 4.5^\circ$), with uniform expansion along $\mathcal{C}^u$: minimal 1D expansion $|\Phi_\alpha'| \ge 1.0198$ everywhere and 25-step contraction $\sup g^{(25)} \le 0.0796 < 1$.
- **Backward-invariant stable cone field** $\mathcal{C}^s(p) = \{(ds, dt) : |\angle((ds, dt), (m_s(s), 1))| \le 6^\circ\}$ (where $m_s(s)$ is an explicit degree-9 polynomial), with uniform area contraction $\det DR_+(p) \le \frac{|F_z(p)|}{|F_z(R_+(p))|} e^{-(11 + 8/3)\tau(p)} \ll 1$ by Liouville's theorem, proving uniform contraction along $\mathcal{C}^s$.

By Tucker (2002) and Araújo–Pacífico–Pujals–Viana (2009), these verified geometric Lorenz conditions guarantee a unique physical SRB probability measure $\mu_{\mathrm{SRB}}$ for $R_+$ on $\mathcal{R}$ (with $\int_{\mathcal{R}} \tau \, d\mu_{\mathrm{SRB}} < \infty$), whose suspension $\mu_{\mathrm{flow}}$ is the unique SRB measure of the 3D Lorenz attractor.

### 2.3 Exact Identity Relating $\lambda_1$ to the Covector Observable $\phi_w$
Because $F_z(p) < 0$ is uniformly bounded away from $0$ and $\|F(p)\|$ is uniformly bounded on the compact set $\mathcal{R}$, the flow projection $\Pi_\Sigma(p) u = u - \frac{u_z}{F_z(p)} F(p)$ induces a uniformly bi-Lipschitz bundle isomorphism $T_p\mathbb{R}^3 / \mathbb{R}F(p) \xrightarrow{\sim} T_p\Sigma$ over $\mathcal{R}$, intertwining $D\varphi_{\tau(p)}(p)$ on the quotient bundle with $DR(p)$ on $T\Sigma$:
$$DR^k(p_0) v_0 = \Pi_\Sigma(p_k) \, D\varphi_{T_k}(p_0) v_0, \qquad T_k = \sum_{j=0}^{k-1} \tau(p_j).$$
Quotienting $T\mathbb{R}^3$ by the invariant 1D flow subbundle $\mathbb{R}F$ removes only the zero Lyapunov exponent $\lambda_2 = 0$, leaving the exponents $\{\lambda_1, \lambda_3\}$ with $\lambda_1 > 0 > \lambda_3$ (since $\lambda_1 + \lambda_2 + \lambda_3 = \operatorname{div} F = -41/3 < 0$).

Introduce the explicit smooth covector field on $\mathcal{R}$:
$$w_0(p) = (1,\; -m_s(s)) \quad \text{in } (s, t)\text{-coordinates},$$
and define the single-return log-expansion observable on $\mathcal{R} \times \mathcal{C}^u$:
$$\phi_w(p, v) = \log \frac{|w_0(R_+(p)) \cdot DR_+(p) v|}{|w_0(p) \cdot v|}.$$
On every box and the core, `run.py` verifies $1 - m_s(s) \mu > 0.1 > 0$ for all $(1, \mu) \in \mathcal{C}^u(p)$, so $c_- \|v\| \le |w_0(p) \cdot v| \le c_+ \|v\|$ uniformly on $\mathcal{R} \times \mathcal{C}^u$ for fixed constants $0 < c_- \le c_+ < \infty$. Because $|w_0 \cdot (-v)| = |w_0 \cdot v|$, the $\mathbb{Z}_2$ folding sign cancels identically, and for any $v_0 \in \mathcal{C}^u(p_0) \setminus \{0\}$ the product telescopes:
$$\sum_{j=0}^{k-1} \phi_w(p_j, v_j) = \log |w_0(p_k) \cdot DR_+^k(p_0) v_0| - \log |w_0(p_0) \cdot v_0| = \log \|DR^k(p_0) v_0\| + O(1).$$
Since $\mathcal{C}^u$ is strictly transverse to the contracted stable bundle $E^s \subset \mathcal{C}^s$, for $\mu_{\mathrm{SRB}}$-a.e. $p_0$ and the unique unstable direction $v^u(p_0) \in \mathcal{C}^u(p_0)$, Oseledets' theorem and Birkhoff's ergodic theorem yield the exact Abramov–Kac formula:
$$\lambda_1 = \lim_{k \to \infty} \frac{\frac{1}{k}\sum_{j=0}^{k-1} \phi_w(p_j, v^u(p_j))}{\frac{1}{k}\sum_{j=0}^{k-1} \tau(p_j)} = \frac{\int_{\mathcal{R}} \phi_w(p, v^u(p)) \, d\mu_{\mathrm{SRB}}(p)}{\int_{\mathcal{R}} \tau(p) \, d\mu_{\mathrm{SRB}}(p)}.$$
Moreover, aligning $w_0(p)$ with the approximate stable direction $m_s(s)$ makes $\phi_w(p, v)$ nearly independent of the direction $v \in \mathcal{C}^u(p)$ (exact orthogonal cancellation in `_check_boxes_trapping_and_cones`), giving tight 2D box enclosures $[\phi_{\mathrm{lo}}, \phi_{\mathrm{hi}}]$ (median width $0.00533$ on the bulk) with zero dependence on the unknown true unstable direction $v^u(p)$.

---

## 3. Zero-Gap 2D-to-1D Reduction (No Holonomy Regularity Gap, No $D^3 R$)

A classical difficulty in rigorous 2D Lorenz proofs is that the true invariant stable foliation is only $C^{1+\alpha}$, not explicitly computable. We avoid any holonomy distortion estimate or third-derivative ($D^3 R$) bound completely by working directly in an **explicit polynomial coordinate**
$$\hat{s}(s, t) = s - p(s)\bigl(t - t_0(s)\bigr), \qquad u(s, t) = \frac{\hat{s}(s, t) - \hat{s}_{\min}}{L_{\hat{s}}} \in [0, 1],$$
where $p(s)$ is an explicit degree-15 polynomial matching the true stable slope along $\gamma_0 = \{(s, t_0(s))\}$, and $[\hat{s}_{\min}, \hat{s}_{\max}]$ strictly encloses $\hat{s}(\mathcal{R})$.

### 3.1 Forward-Invariant Unstable Curvature Family $\mathcal{U}(K_u)$
Define $\mathcal{U}(K_u)$ as the class of $C^2$ unstable curves $\gamma_\alpha = \{(s, t_\alpha(s))\} \subset \mathcal{R}$ satisfying $t_\alpha'(s) \in \mathcal{C}^u$ and $|t_\alpha''(s)| \le K_u(s)$. Pushing forward a curve $\gamma_\alpha$ by $R_+$ satisfies
$$|t_{\alpha, 1}''(s_1)| \le \frac{|s_1' d^2 t_1 - t_1' d^2 s_1| + |\det J_{st}| \cdot |t_\alpha''(s)|}{|s_1'|^3},$$
where $d^2 s_1, d^2 t_1$ are computed directly from the certified 2D $C^2$ Hessians in Stage 1. Stage 2 (`certify_Ku_and_lasota_yorke`) certifies a piecewise-constant upper bound $K_u(s)$ on $2{,}000$ $s$-bins satisfying $F(K_u) \le K_u$ everywhere (including the exit-wall curvature $K_{u,\mathrm{core}} = 1.968$ emerging from $\mathcal{C}_{\mathrm{sad}}$, with contraction factor $\le 0.00088$, median $K_u = 0.202$, and $K_u(\mathrm{core}) = 0.202$).

Using $K_u(\mathrm{core})$, `certify_core_lid_hessian_and_monotonicity` verifies that the core lid Hessian $(V_{uu}, V_{uz}, V_{zz}) = (0.005, 0.295, 0.605)$ enters the certified forward-invariant Hessian box of $\mathcal{C}_{\mathrm{sad}}$ and proves **strict full-term core monotonicity** of the 1D weight $g_\alpha(u) = 1/|\Phi_\alpha'(u)|$ across the entire core with positive margin $+0.3501 > 0$.

### 3.2 Exact Disintegrated Leafwise Lasota–Yorke Inequality
Let $\mu_0$ be a smooth probability measure supported on $\gamma_0 \in \mathcal{U}(K_u)$ with $u$-density $h_0(u) = 6u(1-u)$ vanishing at $u = 0, 1$. Pushing forward $\mu_n = (R_+)^n_* \mu_0 = \sum_\alpha \mu_{n,\alpha}$ decomposes $\mu_n$ into measures on child curves $\gamma_\alpha \in \mathcal{U}(K_u)$ with densities $h_{n,\alpha}(u)$ (extended by $0$ outside $u(\gamma_\alpha)$) and marginal density $\bar{h}_n(u) = \sum_\alpha h_{n,\alpha}(u)$.

By induction on $n$, **every child curve $\gamma_\alpha$ has $h_{n,\alpha} = 0$ at both endpoints**: original endpoints carry $h_{n,\alpha} = 0$, while newly cut endpoints at $\Gamma^\pm$ multiply by $g_\alpha(\Gamma^\pm) = 0$ (proved by $T_{\mathrm{sad}} \to +\infty$ and $\omega_{\mathrm{lo}} > 7.12$). Hence there are **zero boundary jumps** on every individual leaf!

Let $I_i = [i/N, (i+1)/N)$ ($N = 12{,}000$). Using the uniform 2D $C^2$ bounds over all $\gamma_\alpha \in \mathcal{U}(K_u)$, Stage 2 constructs certified bin-wise bounds $[f_{\mathrm{lo}}[i], f_{\mathrm{hi}}[i]] \ni \Phi_\alpha(u)$, $g_{\mathrm{hi}}[i] \ge g_\alpha(u)$, and $dg_{\mathrm{hi}}[i] \ge |g_\alpha'(u)|$ (with exact algebraic $t_\alpha''$ cancellation in $\Phi_\alpha''(\hat{s})$), plus backward-DP weights $M_0 \equiv 1$, $\psi_r[k] = \max_{j \in [j_{\mathrm{lo}}(k), j_{\mathrm{hi}}(k)]} M_r[j]$, $M_{r+1}[k] = g_{\mathrm{hi}}[k]\psi_r[k]$.

Applying the weighted 1-step total variation inequality $\int M_r |d(h_{\alpha, B})| \le \int M_{r+1} |dh_\alpha| + \int \psi_r h_\alpha |dg_\alpha|$ to every leaf $\alpha$, summing over $\alpha$, telescoping $r = 0, \dots, m - 1$ ($m = 25$), and setting $V_n = \sum_\alpha \operatorname{Var}(h_{n,\alpha})$ yields for every $n \ge 0$:
$$V_{n+m} \le \bigl(\sup M_m\bigr) V_n + \sum_{r=0}^{m-1} \frac{1}{2} g_{\mathrm{mono,sum}} \psi_{\mathrm{core}}[r] V_{n+m-1-r} + \sum_{r=0}^{m-1} \sum_{i \notin C} \psi_r[i]\, dg_{\mathrm{hi}}[i]\, (\pi_N \bar{h}_{n+m-1-r})_i,$$
where $(\pi_N f)_i = \int_{I_i} f(u)\,du$, and on the core bin $C$ (`core_mono_bins = (True, True)`) strict monotonicity gives $\operatorname{Var}_C(g_\alpha) \le g_{\mathrm{mono,sum}} = 0.00821$.

1. **Initial purely analytic/Stage-2 bound ($V_0$):** Capping $H_m[i] = \sum_{r=0}^{m-1} \psi_r[i] dg_{\mathrm{hi}}[i]$ (zeroed outside the certified global image support $[f_{\mathrm{lo,glob}}, f_{\mathrm{hi,glob}}] \subset (0, 1)$, where $h_{\mathrm{SRB}} \equiv 0$) at $T_{\mathrm{cap}}$ and using $(\pi_N \bar{h}_k)_i \le \frac{V_k}{2N}$ yields a contracting linear recurrence proving $\sup_n V_n < \infty$ and $\overline{V} := \limsup_{K \to \infty} \frac{1}{K}\sum_{n=0}^{K-1} V_n \le V_0 = 365.08$.
2. **Exact bootstrapped Lasota–Yorke bound:** Taking the Cesàro limit $K \to \infty$ (where $\frac{1}{K}\sum_{n=0}^{K-1} \pi_N \bar{h}_n \to \pi_N h_{\mathrm{SRB}}$, the exact $u$-marginal of $\mu_{\mathrm{SRB}}$) gives, for any cap $H_{\mathrm{cap}} > 0$:
$$\overline{V} \le \Bigl(\sup M_m + a_{\mathrm{core}} + \frac{1}{2N}\sum_i (H_m[i] - H_{\mathrm{cap}})_+\Bigr)\overline{V} + \langle \min(H_m, H_{\mathrm{cap}}),\, \pi_N h_{\mathrm{SRB}} \rangle,$$
with zero bin-projection error on $H_m$ because $H_m$ is piecewise constant on the $N$ bins. By lower semicontinuity of total variation, $\operatorname{Var}(h_{\mathrm{SRB}}) \le \overline{V}$ and $\|h_{\mathrm{SRB}}\|_\infty \le \frac{1}{2}\overline{V}$.

---

## 4. Fiber-Box Interval Ulam Matrix, Joint $(\overline{V}, \varepsilon_P)$ Adjoint Bootstrap, and Singular Tails

### 4.1 2D Fiber-Box Preimages and Exact Column-Error Bound
In Stage 3 (`certify_ulam_and_lyapunov`), for each bin boundary $y_j = j/N$ ($N = 12{,}000$) on both branches $L, R$, `_fiber_to_lohner` encloses the **entire 2D fiber**
$$F(\hat{s}_0) = \{(s, t) \in \mathcal{R} : \hat{s}(s, t) = \hat{s}_0,\; |t - t_0(s)| \le t_{\mathrm{pad}}\}$$
(using 1-piece, adaptive 2-split, 4-split, and 8-split sub-fibers near $\Gamma$ down to $|\hat{s}_0 - s_\Gamma| = 10^{-5}$, certifying the discontinuity bracket $\Gamma \in (u_{\Gamma, L}, u_{\Gamma, R})$ of width $0.0125$ bins) and integrates it with order-10 state-only Lohner-QR (`poincare_return_state_rigorous`), computing Lohner-projected MVT enclosures of $\hat{s}(R_+(F(\hat{s}_0)))$.

Dividing by the certified local expansion lower bound $m_{\mathrm{df}}$ on a verified bin neighborhood encloses the preimages $\Phi_\alpha^{-1}(y_j) \in [a_{B,\mathrm{lo}}[j], a_{B,\mathrm{hi}}[j]]$ **uniformly for every unstable curve $\gamma_\alpha \subset \mathcal{R}$**. Consequently, the exact 1D Ulam matrix $P_{\mathrm{exact},\alpha}$ of every leaf $\gamma_\alpha$ satisfies $P_{\mathrm{lo}} \le P_{\mathrm{exact},\alpha} \le P_{\mathrm{hi}}$ entrywise.

For the float64 column-stochastic midpoint matrix $P_N$ with column $p_m^{(i)}$ (and float64 sum error $|1 - \sum_j p_{m,j}^{(i)}| \le c_{\mathrm{err}, i}$), any probability vector $p_{\mathrm{true}} \in [p_{\mathrm{lo}}, p_{\mathrm{hi}}]$ obeys the exact $\ell^1$ bound
$$\|p_{\mathrm{true}} - p_m^{(i)}\|_1 \le 2 \min\!\left(\sum_j (p_{\mathrm{hi}, j} - p_{m, j})_+,\; \sum_j (p_{m, j} - p_{\mathrm{lo}, j})_+\right) + c_{\mathrm{err}, i} =: \varepsilon_{\mathrm{col}}[i].$$
Setting $\varepsilon_{\mathrm{eff}}[i] = \varepsilon_{\mathrm{col}}[i]$ on the certified support $[f_{\mathrm{lo,glob}}, f_{\mathrm{hi,glob}}]$ and $0$ outside, taking the Cesàro limit of $\pi_N \bar{h}_{n+1} - P_N \pi_N \bar{h}_n$ over all leaves $\alpha$ gives the exact 2D Ulam defect bound
$$\|(I - P_N)\pi_N h_{\mathrm{SRB}}\|_1 \le \frac{\overline{V}}{2N} + \langle \varepsilon_{\mathrm{eff}},\, \pi_N h_{\mathrm{SRB}} \rangle =: d_{\mathrm{proj}}(\overline{V}) + \varepsilon_P.$$

### 4.2 Outward-Rounded Interval Adjoint Coboundary & Non-Circular Bootstrap
Let $q \ge 0$ be the approximate stationary vector of $P_N$ with outward-rounded residual $\|P_N q - q\|_1 \le r_q = 7.28 \times 10^{-15}$ and normalization error $|1 - \sum_i q_i| \le q_{\mathrm{sum,err}}$. For any bin observable $w \in \mathbb{R}^N$, defining $S_K = \sum_{k=0}^{K-1} \bigl((P_N^T)^k w - \langle w, q \rangle \mathbf{1}\bigr)$ ($K = 60$), the exact telescoping identity
$$w = (I - P_N^T) S_K + (P_N^T)^K w + K \langle w, q \rangle (\mathbf{1} - P_N^T \mathbf{1})$$
yields the outward-rounded interval bound (`_run_iv_adjoint`):
$$|\langle w, \pi_N h_{\mathrm{SRB}} \rangle - \langle w, q \rangle| \le \operatorname{rem}_{\mathrm{exact}}(w) + \frac{1}{2}\operatorname{osc}(S_K) \cdot \delta_1, \qquad \delta_1 = d_{\mathrm{proj}}(\overline{V}) + \varepsilon_P + r_q,$$
where $\operatorname{rem}_{\mathrm{exact}}(w)$ includes both the $K$-step remainder oscillation $\frac{1}{2}\operatorname{osc}((P_N^T)^K w)$ and the tiny float64 column-sum and $q$-sum correction terms.

Starting from the purely Stage-2 proved bound $\overline{V}^{(0)} = V_0 = 365.08$, Stage 4 iterates the coupled inequalities for $\varepsilon_P$ (via capped $\min(\varepsilon_{\mathrm{eff}}, E_{\mathrm{cap}})$) and $\overline{V}$ (via capped $\min(H_m, H_{\mathrm{cap}})$). Every step deduces a strictly tighter proved pair $(\overline{V}^{(k)}, \delta_1^{(k)})$ from already-proved quantities (100% non-circular), converging to:
$$\operatorname{Var}(h_{\mathrm{SRB}}) \le \overline{V} \le 32.210, \qquad d_{\mathrm{proj}} \le 0.00134, \qquad \varepsilon_P \le 0.00213, \qquad \delta_1 \le 0.00347.$$

### 4.3 Truncated Observables, Analytic Logarithmic Singular Tails, and Final Enclosure
Near $\Gamma$, $\phi_w(p)$ and $\tau(p)$ diverge logarithmically like $-a \log |\hat{s} - \hat{s}_\Gamma|$. We truncate at $M_\phi = 6.0$ and $M_\tau = 1.5$ and bound the exact excess tail integrals analytically using $\|h_{\mathrm{SRB}}\|_\infty \le \frac{1}{2}\overline{V}$ and the certified core lower bound $|w(p)| \ge (\partial w/\partial\hat{s})_{\mathrm{lo}} |\hat{s} - \hat{s}_\Gamma|$ (plus any bulk bins exceeding the cap):
$$T_\phi = \int_{\mathcal{R}} (\phi_w - M_\phi)_+ \, d\mu_{\mathrm{SRB}} \le 0.00252, \qquad T_\tau = \int_{\mathcal{R}} (\tau - M_\tau)_+ \, d\mu_{\mathrm{SRB}} \le 0.00016.$$
Let $\lambda_0 = \langle \phi_{\mathrm{mid}}, q \rangle / \langle \tau_{\mathrm{mid}}, q \rangle \approx 0.905217$, and define the bin-wise linear combinations $w_{\mathrm{hi}} = \phi_{M,\mathrm{hi}} - \lambda_0 \tau_{M,\mathrm{lo}}$ and $w_{\mathrm{lo}} = \phi_{M,\mathrm{lo}} - \lambda_0 \tau_{M,\mathrm{hi}}$. Evaluating `_run_iv_adjoint` on $w_{\mathrm{hi}}$, $w_{\mathrm{lo}}$, and $\tau_{M,\mathrm{lo}}$ proves:
$$I_\tau = \int_{\mathcal{R}} \tau \, d\mu_{\mathrm{SRB}} \ge 0.74439 > 0,$$
$$\lambda_1 - \lambda_0 = \frac{\int_{\mathcal{R}} (\phi_w - \lambda_0 \tau) \, d\mu_{\mathrm{SRB}}}{I_\tau} \in \left[\frac{\langle w_{\mathrm{lo}}, q \rangle - \mathrm{err}_{w_{\mathrm{lo}}} - \lambda_0 T_\tau}{I_{\tau,\mathrm{lo}}},\;\; \frac{\langle w_{\mathrm{hi}}, q \rangle + \mathrm{err}_{w_{\mathrm{hi}}} + T_\phi}{I_{\tau,\mathrm{lo}}}\right],$$
which evaluates in exact outward-rounded rational arithmetic (`_format_outward_decimal`) to:
$$\lambda_1 \in [0.865646956,\; 0.948316066] \subset [0.865,\; 0.949].$$

---

## 5. Code-to-Proof Map (`run.py`)

| Proof Component | Functions in `run.py` | Verified Output (1 CPU) |
|---|---|---|
| Outward-rounded float64 IA & zero-`libm`-trust $\sqrt{\cdot},\exp,\log,\tan$ | `iv_add..iv_div`, `iv_sqrt`, `iv_exp`, `iv_log`, `iv_tan_deg` | Exact `Fraction`-verified |
| $C^1$ & $C^2$ Lohner-QR with MVT variational tightening & $(v_u, v_s)$ basis | `lohner_step`, `lohner_step_c2`, `poincare_return_c2` | 60-digit Decimal audited |
| Origin saddle cylinder $\mathcal{C}_{\mathrm{sad}}$ (Riccati, $\Lambda^2 J$, Hessian) | `certify_saddle_cylinder`, `sigma_to_lid_c2`, `exit_wall_to_sigma_c2` | $\mu \in [10.26, 11.95]$, $\omega \in [7.13, 9.75]$ |
| Stage 0: Candidate deg-13 ribbon & deg-15 foliation $\hat{s}$ | `design_candidate_ribbon` | $1.59$ s, $t_{\mathrm{pad}} = 0.003$ |
| Stage 1A & 1C: Core + 2-stage $C^2$ collar & 2D tile coverage | `certify_core_and_collar`, `_verify_rect_covered` | $55.81$ s, $907$ wall tiles, $1{,}093$ boxes |
| Stage 1B: Flow-presubtracted $C^2$ global bulk | `certify_bulk_c2`, `_check_boxes_trapping_and_cones` | $46.47$ s, $1{,}771$ boxes, med $\phi_w = 0.00533$ |
| Stage 2: $K_u(s)$, core lid monotonicity, initial Lasota–Yorke | `certify_Ku_and_lasota_yorke`, `certify_core_lid_hessian_and_monotonicity` | $0.79$ s, mono margin $+0.3501$, $V_0 = 365.08$ |
| Stage 3: Multi-split fiber Ulam ($N = 12{,}000$) | `_fiber_to_lohner`, `poincare_return_state_rigorous` | $205.6$ s, $\Gamma$ bracket $0.0125$ bins |
| Stage 4: Joint $(\overline{V}, \varepsilon_P)$ adjoint bootstrap & tails | `certify_ulam_and_lyapunov`, `_run_iv_adjoint` | $\overline{V} \le 32.210$, $\delta_1 \le 0.00347$ |
| **Final Certified Enclosure** | `main`, `_format_outward_decimal` | **`["0.865646956", "0.948316066"]` ($317$ s)** |

---

## 6. Reproducing and Verifying

```bash
python3 -I run.py > output.txt
python3 -I tools/physics_claim.py claim.json output.txt
```
Dependencies: Python 3.10+ stdlib and `numpy` (tested with `numpy==2.2.6`, single-threaded `OMP_NUM_THREADS=1`). Peak memory is ~115 MB; single-CPU runtime is ~317 s.

## References
- W. Tucker, *A rigorous ODE solver and Smale's 14th problem*, Foundations of Computational Mathematics **2** (2002), 53–117.
- V. Araújo, M. J. Pacífico, E. R. Pujals, and M. Viana, *Singular-hyperbolic attractors are chaotic*, Transactions of the AMS **361** (2009), 2431–2485.
- S. Galatolo and I. Nisoli, *An elementary approach to rigorous approximation of invariant measures*, SIAM J. Appl. Dyn. Syst. **13** (2014), 958–985.

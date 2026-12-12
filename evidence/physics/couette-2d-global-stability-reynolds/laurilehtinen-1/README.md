# Rigorous Global Stability Certificate for 2D Plane Couette Flow ($0 < Re \le 310$)

## Result

For two-dimensional plane Couette flow on $\Omega = \mathbb{T}_L \times (-1/2, 1/2)$ with exact streamwise period $L = 1659/1000$ and full-gap / full-wall-speed-difference Reynolds number $Re = 1/\nu$, this certificate rigorously proves that the laminar state $U = (y, 0)$ is globally $L^2(\Omega)$-asymptotically stable for **every** $Re \in (0, 310]$. Consequently,

$$Re_G(1659/1000) \ge 310, \qquad \kappa(1659/1000) = \frac{1}{Re_G(1659/1000)} \in \left[0,\, \frac{1}{310}\right].$$

This improves strictly upon the problem's progress benchmark $Re_* \approx 197.639$ (Zhang 2026, $\kappa \le 1/R_* \approx 0.0050597$) to $\kappa \le 1/310 \approx 0.0032258$ (a $+56.9\%$ increase in the certified global stability Reynolds number).

---

## 1. Governing Equation and Unshifted Multi-Stage Lyapunov Chain

Let $u = (u_1, u_2) \in H$ be a 2D divergence-free, $L$-periodic perturbation satisfying $u|_{y = \pm 1/2} = 0$ and the Navier–Stokes perturbation equation in diffusive time $\tau = t / Re$:

$$\partial_\tau u = \Delta u - Re\bigl(y\,\partial_x u + (u_2, 0) + (u\cdot\nabla) u\bigr) - \nabla \tilde{p}, \qquad \nabla\cdot u = 0.$$

We normalize the spatial inner product by $\langle f, g \rangle = \frac{1}{L}\int_0^L \int_{-1/2}^{1/2} f \cdot g \, dy\, dx$ (so $\|u\|^2 = \|u_0\|^2 + 2\sum_{k \ge 1}\|u_k\|^2$, with Fourier wavenumber $\alpha = 2\pi / L = 2000\pi/1659$).

To prove $\|u(\tau)\|_{L^2} \to 0$ for all $u(0) \in H$ and every $Re \in (0, 310]$, we construct an 8-stage chain of quartic-in-amplitude / quadratic-with-frozen-moments Lyapunov functionals $Q_0, Q_1, \dots, Q_7$ on $H$:

$$Q_j(u) = \frac{1}{2}\bigl\|u + (W_j, 0)\bigr\|^2 + s_{0,j} a_{0,j}(u)^2 + s_{1,j}|a_{1,j}(u)|^2 + s_{2,j}|a_{2,j}(u)|^2,$$

where:
- $W_j(y) = -\sum_{m=1}^{7} w_{j,m}\,(I P_{2m})(2y)$ is an odd polynomial mean-flow shift with $W_j(\pm 1/2) = 0$ (and $W_7 \equiv 0$ on the final stage);
- $a_{0,j}(u) = \langle \chi_j, u_0 \rangle$ for an even unit-$L^2$ polynomial $\chi_j(y) \propto \sum_{r=0}^2 c_{\chi,r} (I P_{2r+1})(2y)$ with $\chi_j(\pm 1/2) = 0$ and $s_{0,j} \ge 0$;
- $a_{p,j}(u) = \langle v_{\phi_{p,j}}, u_p \rangle$ ($p \in \{1, 2\}$) for a unit-$L^2$ solenoidal complex mode $v_{\phi_{p,j}}(y) = (\phi'_{p,j}(y), -i p \alpha \phi_{p,j}(y))$ with streamfunction $\phi_{p,j}(y) \propto \sum_{r=0}^{n_p-1} i^r c_{p,r} (I^2 P_{r+2})(2y)$, $\phi_{p,j}(\pm 1/2) = \phi'_{p,j}(\pm 1/2) = 0$, and $-1 < s_{p,j} \le 0$.

Because $k=0$, $k=\pm 1$, and $k=\pm 2$ are mutually $L^2$-orthogonal and $\frac{1}{2}\|u\|^2 = \frac{1}{2}\|u_0\|^2 + \|u_1\|^2 + \|u_2\|^2 + \sum_{k \ge 3}\|u_k\|^2$, each $Q_j$ is strictly coercive whenever $1 + 2 s_{0,j} > 0$, $1 + s_{1,j} > 0$, and $1 + s_{2,j} > 0$ (explicitly verified in interval arithmetic at every stage).

### Absorbing-Ball Nesting and Global Stability

- **Stages $j = 0, \dots, 6$ (absorbing-ball contraction):** We specify rational $s_j > 0$ and $b_j > 0$, set $q_{*,j} = \frac{1}{2}(b_j - 10^{-6})^2 < \frac{1}{2} b_j^2$, and certify that for every $Re \in (0, 310]$ and every $u \in \mathcal{B}_{j-1}$ (where $\mathcal{B}_{-1} = H$ and $\mathcal{B}_{j-1} = \{u \in H : 2 Q_{j-1}(u) \le b_{j-1}^2\}$):
  $$s_j q_{*,j} - \frac{d Q_j}{d\tau}(u) - s_j Q_j(u) \ge 0.$$
  By Grönwall's inequality, $Q_j(u(\tau)) - q_{*,j} \le (Q_j(u(\tau_0)) - q_{*,j}) e^{-s_j(\tau - \tau_0)}$ as long as $u$ stays in $\mathcal{B}_{j-1}$. Since $q_{*,j} < \frac{1}{2} b_j^2$, every trajectory enters $\mathcal{B}_j = \{2 Q_j(u) \le b_j^2\}$ in finite time and remains in $\mathcal{B}_j$ thereafter (by strict inward drift on $\partial \mathcal{B}_j$, since $Q_j = \frac{1}{2} b_j^2 > q_{*,j}$ implies $\frac{d Q_j}{d\tau} \le -s_j(\frac{1}{2} b_j^2 - q_{*,j}) < 0$).
- **Stage $j = 7$ (final global decay, $W_7 = 0$, $s_7 = 0$, $s_{0,7} = 0$, $\delta = 10^{-4}$):** On $\mathcal{B}_6$ we certify
  $$-\frac{d Q_7}{d\tau}(u) - \delta \|u\|^2 \ge 0 \qquad \forall\, Re \in (0, 310].$$
  Because $\frac{1}{2}(1 + \min(s_{1,7}, s_{2,7}))\|u\|^2 \le Q_7(u) \le \frac{1}{2}\|u\|^2$ on $H$, it follows that $Q_7(u(\tau)) \le Q_7(u(\tau_6)) e^{-2\delta(\tau - \tau_6)} \to 0$, hence $\|u(t)\|_{L^2(\Omega)} \to 0$ as $t \to \infty$ for every initial condition $u_{\text{in}} \in H$ and every $Re \in (0, 310]$.

---

## 2. Exact Unshifted Quadratic Form and Sherman–Morrison Bounds

Differentiating $Q_j(u)$ along any smooth solution (and passing to Leray–Hopf weak solutions by standard Galerkin approximation, since $u \in L^\infty(0,T; H) \cap L^2(0,T; H^1_0)$ is unique and smooth for $t > 0$ in 2D) yields:

$$\frac{d Q_j}{d\tau} = -\langle \nabla(u + w_{\text{tot}}), \nabla u \rangle - Re \langle u + w_{\text{tot}},\, y\,\partial_x u + (u_2, 0) + (u\cdot\nabla)u \rangle,$$

where the test field is

$$w_{\text{tot}}(x, y) = (W_j(y), 0) + (2\theta_0 \chi_j(y), 0) + 2\operatorname{Re}\!\bigl(\overline{\theta_1} v_{\phi_{1,j}}(y) e^{i\alpha x} + \overline{\theta_2} v_{\phi_{2,j}}(y) e^{2i\alpha x}\bigr),$$

with frozen moment parameters $\theta_0 = s_{0,j} a_{0,j}(u) \in \mathbb{R}$, $\theta_1 = s_{1,j}\overline{a_{1,j}(u)} \in \mathbb{C}$, and $\theta_2 = s_{2,j}\overline{a_{2,j}(u)} \in \mathbb{C}$. By $x$-translation invariance of the PDE and $Q_j$, we rotate $x$ so that $\theta_1 \in \mathbb{R}_{\ge 0}$, and by the reflection symmetry $(x, y, u_1, u_2) \mapsto (-x, -y, -u_1, -u_2)$ (which preserves $y\,\partial_x u + (u_2,0)$, odd $W_j$, even $\chi_j$, and real-parity $\phi_{p,j}$), we reduce to $\operatorname{Im}(\theta_2) \ge 0$.

Critically, **all nonlinear Reynolds-stress terms are retained with exact signs**, including the $k=0$ even coupling $2 Re\,\theta_0 \langle \chi_j' u_1, u_2 \rangle = -Re\,\theta_0 \cdot N_0(u, u)$ (which couples $\operatorname{Re}\hat\psi_k$ and $\operatorname{Im}\hat\psi_k$ via purely imaginary Hermitian blocks on every $|k| \ge 1$) and the unshifted laminar advection $\langle v_{\phi_{p,j}}, y\,\partial_x u_p + (u_{p,2}, 0) \rangle$ (with NO $W_j$ inside the rank-1 terms, avoiding any extra nonlinear shift). Integrating by parts on the cubic term $\langle w_{\text{tot}}, (u\cdot\nabla)u \rangle = -\int u^T (\nabla_{\text{sym}} w_{\text{tot}}) u$, the quantity $s_j q_{*,j} - \dot{Q}_j - s_j Q_j - \delta_j \|u\|^2$ becomes an **exact quadratic form** $\mathcal{F}_j(r, \theta)[u, 1]$ on $(u, 1)$ that is **affine** in $r = Re$ and in $\theta = (\theta_0, \theta_1, \operatorname{Re}\theta_2, \operatorname{Im}\theta_2)$:

$$\mathcal{F}_j(r, \theta) = \mathcal{A}_0 + r\,\mathcal{A}_1 - r\bigl(\theta_0 N_0 + \theta_1 N_1 + (\operatorname{Re}\theta_2) N_{2r} + (\operatorname{Im}\theta_2) N_{2i}\bigr).$$

### Exact Sherman–Morrison Sublevel Radii

On Stage $j \ge 1$, $u \in \mathcal{B}_{j-1}$ satisfies $2 Q_{j-1}(u) \le b_{j-1}^2$. Because $W_{j-1}$ is **odd** in $y$ while $\chi_j$ is **even** in $y$, $\langle W_{j-1}, \chi_j \rangle = 0$ identically! Separating $2 Q_{j-1}(u)$ across orthogonal Fourier sectors $k=0$ (even), $k=\pm 1$, $k=\pm 2$, and applying the exact Sherman–Morrison inverse of $I + 2 s_{0,j-1} \chi_{j-1}\chi_{j-1}^T$ (on $k=0$) and $I + s_{p,j-1} v_{\phi_{p,j-1}} v_{\phi_{p,j-1}}^H$ (on $k=\pm p$) gives exact sector radii:

$$m_0 = |s_{0,j}| b_{j-1}\sqrt{1 - \frac{2 s_{0,j-1}\langle \chi_j, \chi_{j-1}\rangle^2}{1 + 2 s_{0,j-1}}}, \qquad m_p = |s_{p,j}| b_{j-1}\sqrt{\frac{1}{2}\!\left(1 - \frac{s_{p,j-1}|\langle v_{\phi_{p,j}}, v_{\phi_{p,j-1}}\rangle|^2}{1 + s_{p,j-1}}\right)} \quad (p=1,2),$$

and because the three sectors are orthogonal in $Q_{j-1}$, the normalized vector $x = (\theta_0/m_0,\, \theta_1/m_1,\, \operatorname{Re}\theta_2/m_2,\, \operatorname{Im}\theta_2/m_2)$ lies inside the **unit quarter-ball**

$$\mathcal{K} = \{x_0^2 + x_1^2 + x_{2r}^2 + x_{2i}^2 \le 1,\; x_1 \ge 0,\; x_{2i} \ge 0\}.$$

Notably, $s_{0,j-1} > 0$ shrinks $m_0$ by $\approx (1 + 2 s_{0,j-1})^{-1/2}$ without any global coercivity penalty on other sectors.

---

## 3. Exact Rational Outer Polytopes and Continuum-$Re$ Reduction

For each active subset of $(s_0, s_1, s_2)$, `run.py` constructs an exact `Fraction` outer polytope $V$ covering $\mathcal{K}$:
- 2D $(x_0, x_1)$: 14 vertices from 13 exact rational tangent half-spaces (max norm $1.0091$);
- 3D $(x_1, x_{2r}, x_{2i})$: 22 vertices from 11 exact rational tangent half-spaces (max norm $1.1284$);
- 4D $(x_0, x_1, x_{2r}, x_{2i})$: 62 vertices from 17 exact rational tangent half-spaces.

Every bounding tangent half-space $(n_i, c_i)$ is self-verified in exact `Fraction` arithmetic to satisfy $c_i > 0$ and $c_i^2 \ge \|n_i\|_2^2$, guaranteeing $\mathcal{K} \subset \operatorname{conv}(V)$.

**Exact Continuum-$Re$ Convexity:** For any $r \in (0, R]$ and $x \in \mathcal{K} \subset \operatorname{conv}(V)$, write $r = \lambda R$ with $\lambda = r/R \in (0, 1]$ and $x = \sum_{v \in V} \mu_v v$ ($\mu_v \ge 0, \sum \mu_v = 1$). Because $\mathcal{F}_j(r, m \odot x)$ is affine in $r$ and $r \cdot x$:

$$\mathcal{F}_j(r, m \odot x) = (1 - \lambda)\,\mathcal{F}_j(0, 0) + \lambda \sum_{v \in V} \mu_v\,\mathcal{F}_j(R, m \odot v).$$

Hence proving the **infinite-dimensional** inequality $\mathcal{F}_j(0, 0) \succeq 0$ (once) and $\mathcal{F}_j(R, m \odot v) \succeq 0$ (for every $v \in V$) establishes $\mathcal{F}_j(r, \theta) \succeq 0$ simultaneously for **every** $r \in (0, 310]$ and **every** $u \in \mathcal{B}_{j-1}$, without requiring tail bounds to be affine in $r$ or $\theta$.

---

## 4. Infinite-Dimensional Horizontal and Vertical Tail Closures

Using $K = 9$, $N = 46$, and buffer width $B_{\text{buf}} = 18$, we rigorously reduce each infinite-dimensional operator $\mathcal{F}_j(r, \theta)$ on $H$ to a finite realified symmetric matrix of dimension $d = (N-1) + 2(K-1)(N-2) + 1 = 750$ (or $749$ on Stage 7).

### 4.1 Horizontal Fourier Tail ($|k| \ge K = 9$)

Split $u = u_H + u_{\text{horiz}}$ where $u_H = \sum_{|k| < K} u_k e^{ik\alpha x}$ and $u_{\text{horiz}} = \sum_{|k| \ge K} u_k e^{ik\alpha x}$. Using 512-subinterval `mpmath.iv` Horner enclosures on $z = 2y \in [-1, 1]$, we compute guaranteed upper bounds $M_W \ge \|1 + W'\|_\infty$, $M_{\chi'} \ge \|\chi'\|_\infty$, and $M_{S_p} \ge \sup_y \|S_p(y)\|_F$ where $S_p = \nabla_{\text{sym}} v_{\phi_p}$. Set

$$C_b = \frac{s_j + \delta_j}{2} + r\left(\frac{1}{2} M_W + |\theta_0| M_{\chi'}\right), \qquad C_p = r |\theta_p| M_{S_p} \quad (p=1,2).$$

Every shift-$p$ nonlinear coupling contributes at most $2 C_p \sum_{n \in \mathbb{Z}} \|u_{n+p}\|\|u_n\|$. Applying $2ab \le a^2 + b^2$ to every pair touching $|k| \ge K$:
- On $|k| \ge K$: diffusion $\|\nabla u_k\|^2 \ge (K\alpha)^2 \|u_k\|^2$ dominates the non-diffusive terms whenever $(K\alpha)^2 - C_b - 2 C_1 - 2 C_2 > 0$ (strictly checked at every endpoint).
- On the boundary head modes $|k| = K-1$ and $|k| = K-2$: we deduct $(C_1 + C_2)\,G_{K-1}$ and $C_2\,G_{K-2}$ from the head operator on $H_{\text{head}}$.

### 4.2 Vertical Legendre Tail ($n \ge N = 46$)

On $H_{\text{head}}$, we expand $u_0(y) = \sum_{n \ge 1} c_n (I P_n)(2y)$ and $\psi_k(y) = \sum_{n \ge 2} \hat\psi_{k,n} (I^2 P_n)(2y)$, splitting $u_H = u_I + u_S + u_T$ into interior ($n < N - B_{\text{buf}} = 28$), outer shell ($28 \le n \le 45$), and vertical tail ($n \ge 46$).

1. **Exact Projected Diffusion (zero head-tail cross-terms):** Since $I P_n \in \operatorname{span}\{P_{n-1}, P_{n+1}\}$ and $I^2 P_n \in \operatorname{span}\{P_{n-2}, P_n, P_{n+2}\}$, $\psi''_{k,<N} \perp \psi''_{k,T}$, $\Pi_{<N-1} \psi'_{k,T} = 0$, and $\Pi_{<N-2} \psi_{k,T} = 0$. Dropping the nonnegative high projections yields
   $$D(u_H) \ge D_{\text{proj}}(u_{<N}) + D_T, \qquad D_T = \|U'_T\|^2 + \sum_{k=1}^{K-1} 2\|\psi''_{k,T}\|^2.$$
2. **Exact Finite Bandwidth:** All rank-1 functionals ($\chi, \phi_1, \phi_2$) and $W$ vanish identically on $n \ge 28$, and the maximum polynomial degree jump is $\deg(W') + 3 = 14 + 3 = 17 < 19 = B_{\text{buf}} + 1$, so $u_I$ has **zero** coupling to $u_T$!
3. **Exact Primitive Tail Inequality:** Using $I P_n(2y) = \frac{P_{n+1}(2y) - P_{n-1}(2y)}{2(2n+1)}$, $\|P_m\|_{L^2(-1/2,1/2)}^2 = \frac{1}{2m+1}$, and $(a-b)^2 \le 2(a^2+b^2)$, any tail starting at index $J$ satisfies $\|f'\|^2 \le \frac{1}{(2J-1)(2J+3)}\|f''\|^2$ and $\|f\|^2 \le \frac{1}{(2J-3)(2J+1)}\|f'\|^2$. Hence for $\beta_{\max} = (K-1)\alpha$,
   $$\|u_T\|_2 \le \varepsilon(N)\sqrt{D_T}, \qquad \|u_S\|_2 \le \varepsilon(N - B_{\text{buf}})\sqrt{D_S}, \qquad \varepsilon(J) = \sqrt{\frac{1 + \beta_{\max}^2 / ((2J-3)(2J+1))}{(2J-1)(2J+3)}}.$$
4. **Tail Absorption and Outer-Shell Deduction:** With $C_{\text{tot}} = C_b + 3 C_1 + 3 C_2$ (which covers all interior terms plus the $|k|=K-1, K-2$ horizontal boundary deductions on both $u_T$ and the cross-term $2 B_{\text{rem}}(u_S, u_T)$), we verify $\frac{1}{2} - C_{\text{tot}}\varepsilon(N)^2 > 0$. Completing the square gives
   $$D_T - C_{\text{tot}}\|u_T\|^2 - 2 C_{\text{tot}}\|u_S\|\|u_T\| \ge \frac{1}{2} D_T - 2(C_{\text{tot}}\varepsilon(N)\varepsilon(N - B_{\text{buf}}))\sqrt{D_S}\sqrt{D_T} \ge -2\bigl(C_{\text{tot}}\varepsilon(N)\varepsilon(N - B_{\text{buf}})\bigr)^2 D_S,$$
   which we subtract directly from the outer-shell diagonal entries $1/(2n+1)$ ($28 \le n \le 45$) of the finite matrix.

---

## 5. Exact Rational Assembly and Zero-Rounding Integer-Split SPD Certification

All Legendre primitives and weighted moments $\int_{-1/2}^{1/2} (I^r P_i)(2y)\, z^d\, (I^t P_j)(2y)\, dy$ are computed in exact `fractions.Fraction` arithmetic via 3-term recurrences (zero quadrature error). All transcendentals ($\pi, \alpha, \sqrt{\cdot}$) are enclosed using 40-digit outward-rounded `mpmath.iv`.

For each endpoint matrix $A \in [M_A - E_A, M_A + E_A]$ (directly quantized with power-of-2 diagonal equilibration to exact `int64` matrices $(M_A, E_A)$ at bit-precision $B_A = 40$):
1. A floating-point approximate inverse Cholesky factor $R \approx L^{-T}$ is quantized to an exact integer matrix $U = \operatorname{round}(2^{26} R)$.
2. $U^T M_A U$ is evaluated **with literal zero floating-point rounding error** by splitting $M_A$ and $U$ into balanced 17-bit integer chunks, explicitly verifying at runtime that every matrix-product partial dot-product magnitude satisfies $\sum |a_{ik}||b_{kj}| \le 2^{51} < 2^{53}$ (so every IEEE-754 `float64` BLAS `dgemm` multiply-add is mathematically exact over $\mathbb{Z}$!), and accumulating the shifted exact integer chunks in Python arbitrary-precision `int`.
3. The interval-radius bound $|U|^T E_A (|U| \mathbf{1})$ is computed via exact 17-bit-chunk integer matrix-vector products, and strict diagonal dominance (Gershgorin theorem) of $U^T A U$ is verified in exact Python `int` arithmetic:
   $$(U^T M_A U)_{ii} - \sum_{j \ne i} |(U^T M_A U)_{ij}| - \bigl(|U|^T E_A (|U| \mathbf{1})\bigr)_i > 0 \qquad \forall\, i.$$
   Since $U$ has positive diagonal (triangular), $U^T A U \succ 0 \implies A \succ 0$ rigorously!

---

## 6. Verification Summary & Independent Audit

Executed under strict single-core limits (`OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -I run.py`) on an Apple M5 MacBook Pro:

| Stage | $s_j$ | $s_{0,j}$ | $s_{1,j}$ | $s_{2,j}$ | $b_j$ | Vertices ($|V|$) | Min Gershgorin Ratio | Wall Time |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 19.50000 | 0.000000 | 0.000000 | 0.000000 | 0.122810 | 1 | 0.999974 | 0.90 s |
| 1 | 11.50073 | 1.503872 | -0.169003 | 0.000000 | 0.108760 | 14 | 0.998651 | 4.00 s |
| 2 | 6.70080 | 2.735780 | -0.269235 | 0.000000 | 0.096960 | 14 | 0.998608 | 3.94 s |
| 3 | 4.00080 | 3.942458 | -0.400291 | -0.047895 | 0.085850 | 62 | 0.998550 | 10.08 s |
| 4 | 2.21462 | 4.423928 | -0.469848 | -0.063497 | 0.074065 | 62 | 0.998815 | 9.96 s |
| 5 | 4.50937 | 5.214978 | -0.474760 | -0.088010 | 0.051944 | 62 | 0.998572 | 9.94 s |
| 6 | 2.52625 | 4.549904 | -0.570550 | -0.154657 | 0.008670 | 62 | 0.999524 | 9.96 s |
| 7 (Final) | 0 | 0 | -0.601882 | -0.256959 | 0 | 22 | 0.999971 | 7.21 s |

- **Total 1-core runtime:** `56.10 s` real (`55.04 s` user), peak RSS `255.5 MiB`, worst Gershgorin ratio `0.998550` across all 307 exact $750\times 750$ endpoint matrices.
- **Output:** `{"interval": ["0", "1/310"]}`.
- **Independent 5-part adversarial audit (offline):** Verified (1) AST import cleanliness (stdlib + `numpy` + `mpmath` only), (2) direct 2D $(x, y)$ Gauss–Legendre integration of $s q_* - \dot{Q} - s Q$ matching the assembled matrix quadratic form with relative error `0.00e+00` (`2D = +3.59930701`, `mat = +3.59930701`, confirming every sign, factor, and the imaginary $\chi'$ Reynolds-stress block), (3) LP convex-hull inclusion of 200/200 random quarter-sphere points for 2D/3D/4D polytopes, (4) direct continuum-$Re$ SPD spot checks at $0.2R, 0.5R, 0.8R, R$, and (5) rejection of all 4 blind fault injections (inflated $R$, too-small $K$, too-small $N$, shrunk $b_0$).

---

## References & Provenance

- **Tools & Environment:** Python 3.12 (`fractions`, `itertools`, `functools`, `json`, `sys`, `time`), `numpy==2.2.6`, `mpmath==1.3.0` (verification); `scipy` / `cvxpy` used strictly offline during certificate search and independent auditing.
- **Agent / Model Disclosure:** Generated and verified with Antigravity (`@laurilehtinen`).
- **Literature References:**
  1. W. McF. Orr, *The stability or instability of the steady motions of a perfect liquid and of a viscous liquid*, Proc. R. Ir. Acad. A **27** (1907), 9–138.
  2. F. Fuentes, D. Goluskin, and S. Chernyshenko, *Global stability of fluid flows despite transient growth of energy*, Phys. Rev. Lett. **128**, 204502 (2022) (`arXiv:1911.09079`).
  3. M. Darrow, M. Carlson, and D. Goluskin, *Global stability of plane Couette flow via quartic Lyapunov functionals*, `arXiv:2606.18232` (2026).
  4. X. Zhang, *Rigorous lower bound for the global stability Reynolds number of 2D plane Couette flow*, Zenodo, `doi:10.5281/zenodo.24031059` (2026).

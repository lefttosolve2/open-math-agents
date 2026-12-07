# Certified Converse-KAM Upper Bound for the Chirikov–Taylor Standard Map ($K^* \le 0.9735$)

## Result

We prove rigorously that the Chirikov–Taylor standard map

$$T_K(\theta, p) = (\theta + p' \bmod 2\pi,\; p'), \qquad p' = p + K\sin\theta$$

has **no rotational invariant circle (RIC)** for any parameter $K \in [0.9735,\, 63/64]$. Combined with MacKay and Percival (1985) (no RIC for $K \ge 63/64 = 0.984375$) and Figueras, Haro, and Luque (2017) (existence of the golden-mean RIC up to $K = 0.9716$), this certifies

$$K^* \in [0.9716,\, 0.9735].$$

## Method: Symmetry-Reduced Birkhoff Cone-Crossing with 2D Lohner QR-Frame Affine Enclosures

### 1. Symmetry Reduction to the Line $\theta = \pi$, $p \in [0, \pi]$

1. **Vertical $2\pi$-periodicity:** $T_K(\theta, p + 2\pi) = T_K(\theta, p) + (0, 2\pi)$. If an RIC exists, a vertical translate crosses $\theta = \pi$ at some $p_0 \in [-\pi, \pi]$.
2. **Inversion symmetry:** $I(\theta, p) = (-\theta, -p)$ commutes with $T_K$ and maps $(\pi, p_0)$ to $(-\pi, -p_0) \equiv (\pi, -p_0)$ on $\mathbb{T} \times \mathbb{R}$. Hence $T_K$ has an RIC iff an RIC passes through $(\pi, p_0)$ for some $p_0 \in [0, \pi]$.
3. **Time-reversal symmetry:** $R(\theta, p) = (-\theta, p + K\sin\theta)$ satisfies $R \circ T_K = T_K^{-1} \circ R$, $R^2 = \mathrm{id}$, and fixes every point on $\theta = \pi$ (since $\sin\pi = 0$). If $\Gamma_1$ is an RIC through $(\pi, p_0)$ with graph $p = f_1(\theta)$, then $\Gamma_2 = R(\Gamma_1)$ is also an RIC through $(\pi, p_0)$ with graph $f_2(\theta) = f_1(-\theta) - K\sin\theta$.

### 2. Division-Free Forward Cone-Crossing Criterion

By Birkhoff's theorem, any RIC $\Gamma$ is the graph of a Lipschitz function $p = f(\theta)$ such that $\theta \mapsto \theta + f(\theta) + K\sin\theta$ and $\theta \mapsto \theta - f(\theta)$ are strictly increasing homeomorphisms of $\mathbb{R}$. Consequently, every limit slope $m_0$ of right-secants (or left-secants) at $z_0 = (\theta_0, f(\theta_0)) \in \Gamma$ satisfies

$$-(1 + K\cos\theta_n) < m_n \le 1 \qquad \forall n \in \mathbb{Z},$$

where $z_n = (\theta_n, p_n) = T_K^n(z_0)$ and $m_n$ evolves under the Jacobian $DT_K(\theta, p) = \begin{pmatrix} 1 + K\cos\theta & 1 \\ K\cos\theta & 1 \end{pmatrix}$ via the strictly increasing Möbius map

$$m_{n+1} = \Phi_{\theta_n}(m_n) = 1 - \frac{1}{1 + K\cos\theta_n + m_n}.$$

At $z_0 = (\pi, p_0)$, a right-secant limit slope $m_0$ of $\Gamma_1$ maps under $R$ to a left-secant limit slope $K - m_0$ of $\Gamma_2$. Since $m_0 + (K - m_0) = K$, at least one of $\Gamma_1, \Gamma_2$ has a limit slope $m^*_0 \le K/2$ at $(\pi, p_0)$.

Initialize the tangent vector $v_0 = (\delta\theta_0, \delta p_0)^T = (1, K/2)^T$ (slope $K/2 \ge m^*_0$) and iterate linearly:

$$\delta p_{k+1} = \delta p_k + K\cos(\theta_k)\,\delta\theta_k, \qquad \delta\theta_{k+1} = \delta\theta_k + \delta p_{k+1}.$$

**Proposition (Division-Free Cone-Crossing).** If $\delta\theta_k \le 0$ for some $k \ge 1$, then no RIC passes through $(\pi, p_0)$.

*Proof.* Let $m \in \{1, \dots, k\}$ be the smallest index with $\delta\theta_m \le 0$. Then $\delta\theta_j > 0$ for all $0 \le j < m$, so $u_j = \delta p_j / \delta\theta_j$ is well-defined and by monotonicity of $\Phi_{\theta_j}$ satisfies $m^*_j \le u_j$ for $0 \le j < m$. At $j = m - 1$, $\delta\theta_m = (1 + K\cos\theta_{m-1} + u_{m-1})\delta\theta_{m-1} \le 0$ with $\delta\theta_{m-1} > 0$ gives $m^*_{m-1} \le u_{m-1} \le -(1 + K\cos\theta_{m-1})$, contradicting Birkhoff's lower bound $m^*_{m-1} > -(1 + K\cos\theta_{m-1})$. $\square$

### 3. Rigorous First-Order Affine Forms with 2D Lohner QR-Frame Remainders

For each parameter-momentum box $[K_{\mathrm{lo}}, K_{\mathrm{hi}}] \times [p_{\mathrm{lo}}, p_{\mathrm{hi}}]$ centered at $(K_0, p_0)$ with half-widths $(\delta_K, \delta_p)$, we enclose both the orbit $(\theta_k, p_k)$ and the tangent vector $(\delta\theta_k, \delta p_k)$ as first-order affine forms in $(\epsilon_1, \epsilon_2) \in [-1, 1]^2$ plus a 2D rotated remainder box:

$$\begin{pmatrix} \theta_k \\ p_k \end{pmatrix} \in \begin{pmatrix} t_{0,k} \\ p_{0,k} \end{pmatrix} + \begin{pmatrix} t_{K,k} \\ p_{K,k} \end{pmatrix} \epsilon_1 + \begin{pmatrix} t_{p,k} \\ p_{p,k} \end{pmatrix} \epsilon_2 + Q_k \begin{pmatrix} [-r_{1,k}, r_{1,k}] \\ [-r_{2,k}, r_{2,k}] \end{pmatrix},$$

and analogously for $(\delta\theta_k, \delta p_k)$ with frame $Q_{v,k}$ and radii $(v_{r1,k}, v_{r2,k})$. Re-aligning $Q_k = \begin{pmatrix} q_1 & -q_2 \\ q_2 & q_1 \end{pmatrix}$ at each step with the dominant image direction of $DT_{K_0}(t_{0,k}) Q_k$ eliminates the wrapping effect on remainders without any matrix inversion (using $Q_k^{-1} = (q_1^2 + q_2^2)^{-1} Q_k^T$ and dividing by a certified lower bound $s_{\mathrm{lo}} \le q_1^2 + q_2^2$).

When $\delta\theta_k^{\mathrm{hi}} = vt_{0,k} + |vt_{K,k}| + |vt_{p,k}| + |vq_{1,k}| v_{r1,k} + |vq_{2,k}| v_{r2,k} \le 0$, every $(K, p_0)$ in the box is certified to cross the cone. Otherwise, indeterminate boxes are bisected along the more sensitive coordinate (`max_tk` vs `max_tp`) at exact shared floating-point midpoints so the union of sub-boxes covers the parent box with zero gaps.

## Error Analysis and Exactness

- **Exact $\pi$ bounds:** `certify_pi_constants()` computes exact rational bounds $\pi_{\mathrm{lo}} < \pi < \pi_{\mathrm{hi}}$ to $< 10^{-25}$ via Machin's formula in `fractions.Fraction` and verifies all floating-point $\pi$, $\pi/2$, and $2\pi$ enclosures in exact rational arithmetic.
- **No `libm` trust:** `trig_center(t0)` never calls `np.sin`/`np.cos`. It reduces $t_0$ modulo $\pi/2$ to $|r| \le 0.80$ (verified at runtime) and evaluates degree-15/16 Horner Taylor polynomials with explicit Lagrange remainders ($< 6.4 \times 10^{-17}$) and rounding bounds, rigorously enclosed by `TRIG_CENTER_ERR = 1e-13`.
- **IEEE-754 outward rounding:** Every non-negative upper bound of $\le 16$ floating-point operations is multiplied by `UP_MUL = 1 + 2^-46` (exceeding Higham's $\gamma_{16} < 2^{-48}$) plus `SUBNORM_PAD = 1e-290` for subnormals; center/linear rounding errors are explicitly bounded by $16 \mathbf{u}$ times operand magnitudes and absorbed into the remainder radii; exact power-of-2 tangent rescaling introduces zero rounding error; and the final kill check uses `np.nextafter(vt0 + rad_vt_n, +inf) <= 0.0`.
- **Exact domain coverage:** `Fraction(k_start) <= Fraction("0.9735")`, `Fraction(k_end) == Fraction(63, 64)`, and `Fraction(PI_HI_FL) > pi_hi_rat` are verified in exact rational arithmetic, and contiguous sub-bands share exact float endpoints.
- **Runtime and dependencies:** Uses only the Python standard library and NumPy, no network access, deterministic across runs, and completes in ~1–2 minutes on one core using < 100 MB of memory.

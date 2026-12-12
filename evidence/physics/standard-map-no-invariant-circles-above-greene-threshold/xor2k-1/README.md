# Certified Converse-KAM Upper Bound $K^* \le \frac{977}{1000} = 0.977$ for the Chirikov–Taylor Standard Map

## Result
`run.py` proves by a rigorous converse-KAM interval-arithmetic computation that the Chirikov–Taylor standard map
$$T_K(\theta, p) = (\theta + p',\; p'), \qquad p' = p + K \sin\theta, \qquad (\theta, p) \in (\mathbb{R}/2\pi\mathbb{Z}) \times \mathbb{R}$$
has **no rotational invariant circle (RIC)** for **every** parameter value $K \in \left[\frac{977}{1000},\; \frac{63}{64}\right] = [0.977,\; 0.984375]$.

Combined with MacKay & Percival's theorem (Commun. Math. Phys. 98, 1985: no RIC for $K \ge \frac{63}{64}$) and Figueras, Haro & Luque's theorem (Found. Comput. Math. 17, 2017: the golden-mean RIC exists up to $K = 0.9716 = \frac{2429}{2500}$), this certifies
$$K^* \in \left[\frac{2429}{2500},\; \frac{977}{1000}\right] = [0.9716,\; 0.977],$$
cutting **$57.7\%$** of the entire gap between $0.9716$ and the 1985 MacKay–Percival bound $\frac{63}{64} = 0.984375$.

## Complete Mathematical Proof

### 1. Symmetry Reduction to $\theta = \pi$, $p \in [0, \pi]$
Suppose $T_K$ possesses a rotational invariant circle $\Gamma \subset \mathbb{T} \times \mathbb{R}$. By Birkhoff's theorem (Herman 1983, *Sur les courbes invariantes par les difféomorphismes de l'anneau*, Ch. I), $\Gamma$ is the graph $\{(\theta, f(\theta)) : \theta \in \mathbb{T}\}$ of a Lipschitz continuous $2\pi$-periodic function $f : \mathbb{R} \to \mathbb{R}$.

1. **Vertical periodicity:** Since $T_K(\theta, p + 2\pi k) = T_K(\theta, p) + (2\pi k, 2\pi k) \equiv T_K(\theta, p) + (0, 2\pi k)$ on $\mathbb{T} \times \mathbb{R}$, shifting $\Gamma$ vertically by $-2\pi k$ (for the integer $k$ placing $f(\pi) - 2\pi k \in [-\pi, \pi]$) produces another RIC $\Gamma_1$ crossing $\theta = \pi$ at $p_1 \in [-\pi, \pi]$.
2. **Central inversion:** The map $S(\theta, p) = (-\theta, -p)$ commutes with $T_K$ (because $\sin(-\theta) = -\sin\theta$) and satisfies $S(\pi, p_1) = (-\pi, -p_1) \equiv (\pi, -p_1)$ on $\mathbb{T} \times \mathbb{R}$. If $p_1 < 0$, then $\Gamma_2 = S(\Gamma_1)$ is an RIC passing through $(\pi, p_0)$ with $p_0 = -p_1 \in (0, \pi]$.

Therefore, $T_K$ has a rotational invariant circle **if and only if** it has one passing through $z_0 = (\pi, p_0)$ for some $p_0 \in [0, \pi]$.

### 2. Strict Positivity of Tangent $\theta$-Components (No Differentiability Assumed on $f$)
Let $\Gamma = \{(\theta, f(\theta))\}$ be any RIC passing through $z_0 = (\pi, p_0)$ with $p_0 \in [0, \pi]$. Because $f$ is Lipschitz (say with constant $L$) and $T_K|_\Gamma$ lifts to a strictly increasing circle homeomorphism $\theta \mapsto \theta_n(\theta)$ for every $n \in \mathbb{Z}$, choose a sequence $h_k \to 0^+$ such that the left-hand secant slope limit
$$m_0^- := \lim_{k\to\infty} \frac{f(\pi) - f(\pi - h_k)}{h_k} \in [-L, L]$$
exists (by compactness of $[-L, L]$). For each fixed $n \in \mathbb{Z}$, let $z_n = T_K^n(\pi, f(\pi))$ and $\tilde z_n^{(k)} = T_K^n(\pi - h_k, f(\pi - h_k))$. Since $T_K^n$ is $C^\infty$,
$$\begin{pmatrix} a_n(m_0^-) \\ b_n(m_0^-) \end{pmatrix} := DT_K^n(z_0) \begin{pmatrix} 1 \\ m_0^- \end{pmatrix} = \lim_{k\to\infty} \frac{z_n - \tilde z_n^{(k)}}{h_k}.$$
Because $\theta_n(\pi) > \theta_n(\pi - h_k)$ for all $k$ and all $n \in \mathbb{Z}$, we have $a_n(m_0^-) \ge 0$ for every $n \in \mathbb{Z}$. Moreover, $a_n(m_0^-)$ cannot vanish for any $n$: since $\det DT_K^n(z_0) = 1$, $a_n = 0$ implies $b_n \ne 0$, and the linearized map
$$DT_K(\theta_n, p_n) = \begin{pmatrix} 1 + K\cos\theta_n & 1 \\ K\cos\theta_n & 1 \end{pmatrix}, \qquad DT_K^{-1}(\theta_n, p_n) = \begin{pmatrix} 1 & -1 \\ -K\cos\theta_{n-1} & 1 + K\cos\theta_{n-1} \end{pmatrix}$$
yields $a_{n+1} = b_n$ and $a_{n-1} = -b_n$, so one of $a_{n+1}, a_{n-1}$ would be strictly negative — contradicting $a_j \ge 0$ for all $j \in \mathbb{Z}$. Hence
$$a_n(m_0^-) > 0 \qquad \text{strictly for every } n \in \mathbb{Z}.$$

### 3. Time-Reversibility Averaging at $\theta = \pi$
The involution $R(\theta, p) = (-\theta,\; p + K\sin\theta)$ satisfies $R^2 = \mathrm{id}$ and $R \circ T_K = T_K^{-1} \circ R$. Therefore $R(\Gamma)$ is also a $T_K$-invariant rotational invariant circle, given as the graph of $\tilde f(\phi) := f(-\phi) - K\sin\phi$, passing through the exact same point $z_0 = (\pi, p_0)$ (since $\tilde f(\pi) = f(-\pi) - K\sin\pi = f(\pi) = p_0$). Along the **same** sequence $h_k \to 0^+$, the right-hand secant slopes of $\tilde f$ at $\pi$ converge to
$$\lim_{k\to\infty} \frac{\tilde f(\pi + h_k) - \tilde f(\pi)}{h_k} = \lim_{k\to\infty} \left(-\frac{f(\pi) - f(\pi - h_k)}{h_k} + K\frac{\sin h_k}{h_k}\right) = K - m_0^-.$$
Applying the same argument to $R(\Gamma)$ at $z_0 = (\pi, p_0)$ gives $a_n(K - m_0^-) > 0$ strictly for every $n \in \mathbb{Z}$. Since $m \mapsto a_n(m) = \big[DT_K^n(z_0)(1, m)^T\big]_\theta$ is affine in $m$, averaging yields
$$\alpha_n := a_n\!\left(\frac{K}{2}\right) = \frac{a_n(m_0^-) + a_n(K - m_0^-)}{2} > 0 \qquad \text{strictly for every } n \ge 1.$$

### 4. One-Sided Slope-Ratio Criterion (Zero Tangent Wrapping)
Define $(\alpha_n, \beta_n)^T := DT_K^n(\pi, p_0)(1, K/2)^T$ with $(\alpha_0, \beta_0) = (1, K/2)$. While $\alpha_0, \dots, \alpha_n > 0$, define the slope ratio $m_n := \beta_n / \alpha_n$ ($m_0 = K/2$). The Jacobian step $\beta_{n+1} = K\cos\theta_n \cdot \alpha_n + \beta_n$, $\alpha_{n+1} = \alpha_n + \beta_{n+1}$ gives
$$\frac{\alpha_{n+1}}{\alpha_n} = d_n := 1 + K\cos\theta_n + m_n, \qquad m_{n+1} = \frac{\beta_{n+1}}{\alpha_{n+1}} = 1 - \frac{1}{d_n}.$$
Suppose we maintain an upper bound $m_{\mathrm{hi}}^{(n)} \ge m_n$ valid for every point $(K, p_0)$ in a box $B = [k_{\mathrm{lo}}, k_{\mathrm{hi}}] \times [p_{\mathrm{lo}}, p_{\mathrm{hi}}]$ that still satisfies $\alpha_1, \dots, \alpha_n > 0$ (starting from $m_{\mathrm{hi}}^{(0)} \ge k_{\mathrm{hi}}/2$). Let $c_{\mathrm{hi}}^{(n)} \ge \max_{(K, p_0) \in B} \cos\theta_n$, $Kc_{\mathrm{hi}}^{(n)} \ge \max(k_{\mathrm{lo}} c_{\mathrm{hi}}^{(n)}, k_{\mathrm{hi}} c_{\mathrm{hi}}^{(n)})$, and $d_{\mathrm{hi}}^{(n)} \ge 1 + Kc_{\mathrm{hi}}^{(n)} + m_{\mathrm{hi}}^{(n)}$.
- If $d_{\mathrm{hi}}^{(n)} \le 0$, then **every** surviving point in $B$ has $d_n \le 0$, hence $\alpha_{n+1} \le 0$: **no RIC can pass through $(\pi, p_0)$ for any $(K, p_0) \in B$**.
- If $d_{\mathrm{hi}}^{(n)} > 0$, then every point in $B$ that also survives step $n+1$ satisfies $0 < d_n \le d_{\mathrm{hi}}^{(n)}$, hence $m_{n+1} = 1 - 1/d_n \le 1 - 1/d_{\mathrm{hi}}^{(n)} =: m_{\mathrm{hi}}^{(n+1)}$.

Because we track only the scalar upper bound $m_{\mathrm{hi}}$, there is no pole at $d_n = 0$ and zero wrapping effect in the tangent recurrence.

## Interval Arithmetic & Rounding-Error Analysis (`run.py`)
1. **Gap-free continuum coverage:** The parameter interval $[k_{\mathrm{lo}}, k_{\mathrm{hi}}]$ is chosen strictly outward of exact $[\frac{977}{1000}, \frac{63}{64}]$ and verified by `fractions.Fraction` assertions (`Fraction(k_lo_f) <= Fraction(977, 1000)` and `Fraction(k_hi_f) >= Fraction(63, 64)`). The momentum domain $[0, \pi]$ is covered by 1024 gap-free subintervals ending at `PI_HI = nextafter(math.pi, 4.0) > pi`. Every adaptive bisection uses the exact float midpoint as both the left upper bound and right lower bound, guaranteeing zero gaps.
2. **Lohner 2D orthogonal-frame enclosure:** To eliminate the wrapping effect over $N \le 280$ steps, each box's orbit deviation $(\theta_n - \hat\theta_n, p_n - \hat p_n)^T \pmod{2\pi\mathbb{Z} \times \{0\}}$ is enclosed as $\delta_K (j_\theta, j_p)^T + \xi_1 q_1 + \xi_2 q_2$ with $|\xi_1| \le r_1, |\xi_2| \le r_2$, where $Q = [q_1, q_2]$ ($q_2 = (-q_{1y}, q_{1x})$) is realigned with the dominant tangent direction at every step. We do **not** assume $\|q_1\| = 1$: the exact inverse $Q^{-1} = \Delta^{-1} Q^T$ uses an explicitly downward-rounded determinant lower bound $\Delta_{\mathrm{lo}} \le q_{1x}^2 + q_{1y}^2$.
3. **Outward rounding & trig margins:** Every center-orbit update is reduced modulo $2\pi$ so $|\hat\theta_n| \le \pi + 10^{-12}$, keeping all `sin`/`cos` evaluations inside $[-4, 4]$ where IEEE-754 libm error is $< 1$ ULP ($< 2.3 \times 10^{-16}$); we use a $> 40\times$ conservative margin `EPS_TRIG = 1e-14`. All nonlinear Taylor remainders ($\frac{1}{2} R^2$), $2\pi$-reduction errors, center-step rounding, linear-action rounding, and $Q^{-1}$ projections are folded explicitly into $(r_1, r_2)$ with outward `np.nextafter` and generous $16u$–$32u$ multipliers ($u = 2^{-53}$). Every `d_hi` and `m_hi` step uses explicit `np.nextafter(..., +-np.inf)`.
4. **Independent non-triviality check:** `run.py` verifies at startup that the exact same criterion does **not** kill orbits at $K = 0.5$ (where KAM circles exist, $>100/401$ test points survive 120 iterates).

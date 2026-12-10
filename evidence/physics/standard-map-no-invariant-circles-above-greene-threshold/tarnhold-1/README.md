# Certified Upper Bound on the Critical Parameter $K^*$ of the Chirikov–Taylor Standard Map

## Result

We rigorously certify that the Chirikov–Taylor standard map
$$T_K(\theta, p) = (\theta + p', \; p'), \qquad p' = p + K \sin\theta, \qquad (\theta, p) \in \mathbb{T} \times \mathbb{R},$$
has **no rotational invariant circle (RIC)** for any parameter $K \in [125/128, 63/64] = [0.9765625, 0.984375]$.

Combined with:
- MacKay and Percival (1985, *Comm. Math. Phys.* 98, 469–512), who proved no RIC exists for any $K \ge 63/64 = 0.984375$, and
- Figueras, Haro and Luque (2017, *Found. Comput. Math.* 17, 1123–1193), who proved the golden-mean RIC exists up to $K = 0.9716 = 2429/2500$,

this establishes the rigorous enclosure
$$K^* \in \left[\frac{2429}{2500},\; \frac{125}{128}\right] = [0.9716,\; 0.9765625],$$
eliminating over 61% of the 41-year-old gap $[0.9716, 63/64]$.

## Mathematical Proof of the Converse KAM Criterion

1. **Reduction to the minimax symmetry line $\{\pi\} \times [0, \pi]$.**
   By Birkhoff's theorem, every RIC $C$ is the graph of a Lipschitz function $p = f(\theta)$ over $\mathbb{T} = \mathbb{R}/2\pi\mathbb{Z}$, so it intersects $\theta = \pi$ at $(\pi, f(\pi))$.
   Since $T_K(\theta, p + 2\pi) = T_K(\theta, p) + (0, 2\pi)$, translating $C$ vertically by an integer multiple of $2\pi$ yields an RIC passing through $(\pi, p_0)$ with $p_0 \in [-\pi, \pi]$.
   Since $T_K$ commutes with $R_1(\theta, p) = (-\theta, -p)$ and $R_1(\pi, p_0) \equiv (\pi, -p_0) \pmod{2\pi}$, replacing $C$ by $R_1(C)$ when $p_0 \in [-\pi, 0]$ yields an RIC passing through $(\pi, p_0)$ with $p_0 \in [0, \pi]$.

2. **Birkhoff slope bounds and limiting tangent slopes.**
   Because $T_K$ is a monotone twist map ($\partial\theta'/\partial p = 1 > 0$), $T_K|_C$ is an orientation-preserving circle homeomorphism. Its lift to $\mathbb{R}$ is strictly increasing both forward ($\theta_1 < \theta_2 \implies \theta_1 + f(\theta_1) + K\sin\theta_1 < \theta_2 + f(\theta_2) + K\sin\theta_2$) and backward ($\theta_1' < \theta_2' \implies \theta_1' - f(\theta_1') < \theta_2' - f(\theta_2')$).
   At every point of differentiability of $f$, the slope $s = f'(\theta)$ satisfies $-1 - K\cos\theta \le s \le 1$, and $DT_K(\theta, p)(1, s)^T = (1 + K\cos\theta + s, K\cos\theta + s)^T$ cannot be vertical, so $1 + K\cos\theta + s > 0$ and the image slope is
   $$s' = F_\theta(s) := 1 - \frac{1}{1 + K\cos\theta + s}.$$
   Since $1 + K\cos\theta + s = (1 - s')^{-1} \ge (2 + K)^{-1} > 0$, all slopes lie in the compact interval $[-1-K, 1 - (2+K)^{-1}]$.
   By Rademacher's theorem, $f$ is differentiable on a dense set. Approximating $z_0 = (\pi, p_0) \in C$ by points of differentiability $w_0^{(m)} \to z_0$ and passing to a convergent subsequence of slopes $s_0^{(m)} \to s_0$, continuity of $T_K^n$ and $DT_K$ yields a sequence of slopes $s_n$ along $z_n = (\theta_n, p_n) = T_K^n(z_0)$ satisfying $1 + K\cos\theta_n + s_n \ge (2+K)^{-1} > 0$ and $s_{n+1} = F_{\theta_n}(s_n)$ for all $n \ge 0$.

3. **Reversing symmetry $S_0$ on $\theta = \pi$.**
   The involution $S_0(\theta, p) = (-\theta, p + K\sin\theta)$ satisfies $T_K \circ S_0 = S_0 \circ T_K^{-1}$ and fixes $(\pi, p_0)$. Hence $\tilde{C} = S_0(C)$ is also an RIC passing through $(\pi, p_0)$, with graph $\tilde{f}(\phi) = f(-\phi) - K\sin\phi$. Its limiting tangent slope at $(\pi, p_0)$ along $S_0(w_0^{(m)})$ is $\tilde{s}_0 = -s_0 - K\cos\pi = K - s_0$. Since $\min(s_0, K - s_0) \le K/2$, at least one of $C, \tilde{C}$ passes through $(\pi, p_0)$ with limiting slope $s_0 \le K/2$.

4. **Monotonicity cone-crossing test (MacKay–Percival 1985).**
   The map $F_\theta(s) = 1 - (1 + K\cos\theta + s)^{-1}$ is strictly increasing in both $s$ and $K\cos\theta$ on $\{1 + K\cos\theta + s > 0\}$. Starting from $\bar{s}_0 \ge K/2$ and inductively maintaining $s_n \le \bar{s}_n$ and $D_n \ge 1 + K\cos\theta_n + \bar{s}_n$:
   - if $D_n \le 0$, then $1 + K\cos\theta_n + s_n \le D_n \le 0$, a contradiction;
   - otherwise $D_n > 0$ and $\bar{s}_{n+1} \ge 1 - 1/D_n \ge s_{n+1}$.
   Thus $D_n \le 0$ for any $n \ge 0$ certifies that no RIC passes through $(\pi, p_0)$ at parameter $K$.

## Numerical Method and Rigorous Error Analysis

`run.py` partitions $[125/128, 63/64] = [1000/1024, 1008/1024]$ into 8 exact dyadic slices of width $1/1024$ (all endpoints are exact IEEE 754 binary64 floats). On each slice $[K_a, K_b]$, we use the exact dyadic sheared coordinate $\tilde{p} = p - \frac{3}{32}(K - K_a)$ and cover $[-\text{pad}, \text{PI\_HI}] \times [K_a, K_b] \supset [0, \pi] \times [K_a, K_b]$ via adaptive bisection.

Each box $(u, v) \in [-1, 1]^2$ is propagated through $T_K$ using a **1st-order Taylor model with 2D Lohner QR remainder frame**:
$$(\theta_n, p_n) \in (\theta_0, p_0) + (\theta_u, p_u)u + (\theta_v, p_v)v + Q_n([-r_1, r_1] \times [-r_2, r_2]),$$
where $Q_n = \begin{pmatrix} q_1 & -q_2 \\ q_2 & q_1 \end{pmatrix}$ is re-aligned to the dominant expanding column at every step and inverted using a rigorous lower bound on its exact determinant $q_1^2 + q_2^2$ (no assumption of exact unit length).

All error bounds are strictly conservative:
- **IEEE 754 binary64 outward rounding:** Unit roundoff is $u = 2^{-53}$. Every arithmetic rounding error is bounded using `EPS = 2**-51` ($4u$) and `ETA = 2**-1000`, giving $>2\times$ margin even after accounting for rounding in the error-bound expressions themselves. Finite checks (`math.isfinite`) prevent any `NaN`/`Inf` from certifying a box.
- **Self-contained trigonometric evaluation:** `sin(th0)` and `cos(th0)` are evaluated without relying on `libm` accuracy, via range reduction $t = \theta_0 - q \cdot \text{HALF\_PI}$ with explicit checks $|\theta_0| \le 2000$ ($|q| \le 1274$) and $|t| \le 0.79$, followed by degree-13 sine and degree-14 cosine Horner Taylor polynomials. The sum of range-reduction error ($< 5.3 \times 10^{-13}$), Lagrange remainders ($0.79^{15}/15! < 2.23 \times 10^{-14}$ and $0.79^{16}/16! < 1.11 \times 10^{-15}$), and Horner rounding ($< 2.3 \times 10^{-15}$) is strictly below `TRIG_ERR = 2**-40` ($\approx 9.09 \times 10^{-13}$).
- **Nonlinear Taylor remainder:** $\sin(\theta) - (\sin\theta_0 + \cos\theta_0(\theta - \theta_0))$ is bounded by $\frac{1}{2}r_\theta^2 + \text{TRIG\_ERR}(1 + r_\theta)$, and $\cos(\theta) \le \cos\theta_0 + |\sin\theta_0| r_\theta + \frac{1}{2}r_\theta^2 + \text{TRIG\_ERR}(1 + r_\theta)$ (capped at $1$).
- **Gap-free bisection:** Every split uses `0.5 * (lo + hi)` and asserts `lo < mid < hi`, raising an exception if any box reaches precision limits without certifying.

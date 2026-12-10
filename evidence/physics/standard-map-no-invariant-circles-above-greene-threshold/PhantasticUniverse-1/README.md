# Certified Converse-KAM Upper Bound $K^* \le 0.974$ for the Chirikov Standard Map

This submission certifies the rigorous enclosure

$$K^* \in [0.9716,\; 0.974]$$

for the critical parameter $K^* = \sup\{K \ge 0 : T_K \text{ has a rotational invariant circle}\}$ of the Chirikov–Taylor standard map $T_K(\theta, p) = (\theta + p',\; p')$, $p' = p + K\sin\theta$ on $\mathbb{T} \times \mathbb{R}$.

- **Upper bound ($K^* \le 0.974$):** Proves that $T_K$ has **no rotational invariant circle for every $K \in [0.974,\; 63/64]$** (combining with MacKay & Percival 1985 for $K \ge 63/64$), improving the 41-year-old MacKay & Percival (1985) range bound $63/64 = 0.984375$ by **$-0.010375$** and closing **81.2%** of the gap to the published lower bound $0.9716$.
- **Lower bound ($K^* \ge 0.9716$):** Proved by J.-Ll. Figueras, À. Haro, and A. Luque, *Rigorous computer-assisted application of KAM theory: a modern approach*, Found. Comput. Math. 17 (2017), 1123–1193 (arXiv:1601.00084).

---

## 1. Mathematical Proof

### 1.1 Reduction to the Reversible Symmetry Segment $\{\theta_0 = \pi,\; p_0 \in [0, \pi]\}$
The standard map $T_K$ commutes with vertical translation $(0, 2\pi)$ and central inversion $S(\theta, p) = (-\theta, -p)$. By Birkhoff's theorem, any rotational invariant circle (RIC) $\Gamma$ is the graph $p = f(\theta)$ of a Lipschitz function over $\mathbb{T} = \mathbb{R}/2\pi\mathbb{Z}$. Translating $\Gamma$ by $(0, 2\pi k)$ places $f(\pi) \in [-\pi, \pi]$; if $f(\pi) \in [-\pi, 0]$, applying $S$ produces an RIC $S(\Gamma)$ passing through $(-\pi, -f(\pi)) \equiv (\pi, -f(\pi))$ with $-f(\pi) \in [0, \pi]$. Thus, if $T_K$ admits any RIC, it admits one passing through $(\pi, p_0)$ for some $p_0 \in [0, \pi]$.

### 1.2 Palindromic Action-Hessian Splitting & One-Sided Monotone Sturm Lemma
By Birkhoff / Aubry–Mather / MacKay–Percival (1985), every orbit $(\theta_n, p_n)$ on an RIC is action-minimizing: for every $N \ge 1$, the $(2N+1) \times (2N+1)$ tridiagonal action Hessian $H_{[-N,N]}$ (diagonal $a_n = 2 + K\cos\theta_n$, off-diagonal $-1$) is positive semidefinite.

Because the time-reversing involution $R(\theta, p) = (-\theta, p + K\sin\theta)$ satisfies $R \circ T_K = T_K^{-1} \circ R$ and $R(\pi, p_0) = (\pi, p_0)$, every orbit starting at $(\pi, p_0)$ obeys $\theta_{-n} = -\theta_n \pmod{2\pi}$ and hence $a_{-n} = a_n$ for all $n \ge 1$. Restricting $Q(\delta\theta) = \delta\theta^T H_{[-N,N]} \delta\theta$ to even ($\delta\theta_{-k} = \delta\theta_k$) and odd ($\delta\theta_{-k} = -\delta\theta_k$, $\delta\theta_0 = 0$) variations gives tridiagonal forms whose $LDL^T$ pivots satisfy:
- **Even:** $s^E_0 = 1 - K/2$, $s^E_n = a_n - 1/s^E_{n-1}$ ($n \ge 1$);
- **Odd:** $s^D_1 = a_1$, $s^D_n = a_n - 1/s^D_{n-1}$ ($n \ge 2$).

If $s^E_k = 0$ for some $k \ge 0$, the zero eigenvector $v$ on $[-k, k]$ with $v_k = 1$ can be extended by $v_{k+1} = \varepsilon$ to give $Q = -2\varepsilon + a_{k+1}\varepsilon^2 < 0$ for small $\varepsilon > 0$, contradicting $H_{[-k-1,k+1]} \succeq 0$. Hence any point on an RIC satisfies $s^E_n > 0$ ($n \ge 0$) and $s^D_n > 0$ ($n \ge 1$). Because $s \mapsto a - 1/s$ is strictly increasing on $(0, \infty)$, any sequence of upper bounds $u^E_0 \ge \sup_B (1 - K/2)$, $a_{n,\mathrm{hi}} \ge \sup_B a_n$, $u^E_n = a_{n,\mathrm{hi}} - 1/u^E_{n-1}$ (and similarly $u^D_n$) satisfies $0 < s^E_n \le u^E_n$ on any surviving point in a box $B$. Therefore $u^E_n < 0$ or $u^D_n < 0$ rigorously excludes the entire box $B$.

---

## 2. Rigorous Outward-Rounded 2×2 QR-Lohner Enclosure & Verification

1. **Exact dyadic parameter covering (zero gaps):** $[0.974, 63/64]$ is covered by 5 contiguous exact dyadic subintervals with endpoints $m / 2^{16}$ from $63832/2^{16} = 0.9739990234375 < 0.974$ to $64512/2^{16} = 63/64$. To align parameter boxes with the dominant golden-cantorus ridge $p_0(K)$, we apply the exact dyadic linear shear $p_0 = q + \alpha(K - K_{\mathrm{mid}})$ ($\alpha = 15/128$) over the exact dyadic domain $q \in [-1/128,\; 101/32]$, verified in exact `Fraction` and 50-digit `mpmath.iv` arithmetic to cover $[0, \pi]$ for all $K$ in each slice. Every initial box and every binary subdivision (with asserted radius $\ge 2^{-48}$) is bit-exact in IEEE-754 binary64.
2. **2×2 QR-Lohner propagation:** For each box $(q_m \pm r_q, K_m \pm r_k)$, the true state $(\theta_n, p_n)$ is enclosed as midpoint plus linear terms in $(\delta q, \delta K)$ plus an orthogonal-frame remainder $Q_n([-R_1, R_1] \times [-R_2, R_2])$. All nonlinear Taylor remainders ($\frac{1}{2} K_m R_\theta^2 + r_k R_\theta$), conservative `libm` trigonometric bounds ($\delta_{\mathrm{trig}} = 8 \cdot 2^{-53}$), `2\pi`-wrap enclosure errors (`mpmath.iv`), midpoint rounding, linear-derivative rounding, and $Q_{\mathrm{new}}^{-1} M_n Q_n$ rounding are rigorously absorbed into $(R_1, R_2)$ using upward-padded IEEE-754 bounds.
3. **Outward-rounded Sturm test:** Each $c_{\mathrm{hi}}$, $a_{\mathrm{hi}}$, $u^E_n$, and $u^D_n$ is rigorously upper-bounded with explicit IEEE-754 unit roundoff $u = 2^{-53}$, and a box is pruned only when $u^E_n < 0$ or $u^D_n < 0$.

---

## 3. Reproducibility & Provenance

- Run `python3 -I run.py` (Python 3.12 with `numpy` and `mpmath`, no network; ~13.8 KB zero-blob script, completes in ~2.5 minutes on 1 CPU core, < 150 MB RAM; prints `{"interval": ["0.9716", "0.974"]}`).
- Assisted by Antigravity / Gemini for sheared QR-Lohner algorithm design and certification scripting; the entire parameter domain $[0.974, 63/64]$ is certified from scratch by `run.py`.

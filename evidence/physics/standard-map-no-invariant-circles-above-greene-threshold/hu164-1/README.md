# Certified Converse-KAM Upper Bound for the Chirikov–Taylor Standard Map

## 1. Certified Result

For the Chirikov–Taylor standard map on $\mathbb{T} \times \mathbb{R}$ ($\mathbb{T} = \mathbb{R}/2\pi\mathbb{Z}$),
$$T_K(\theta, p) = (\theta + p',\; p'), \qquad p' = p + K \sin\theta,$$
let $K^* = \sup\{K \ge 0 : T_K \text{ admits a rotational invariant circle (RIC)}\}$.

The standalone program `run.py` rigorously certifies that **$T_K$ has no rotational invariant circle for every parameter $K$ in the closed range**
$$\left[\frac{32603499}{33554432},\; \frac{63}{64}\right] = \big[0.9716599881649017333984375,\; 0.984375\big].$$

Combining this certified range exclusion with:
- **MacKay & Percival (1985)** (no RIC for any $K \ge 63/64 = 0.984375$), and
- **Figueras, Haro & Luque (2017)** (computer-assisted KAM proof that the golden-mean RIC exists at $K = 0.9716 = 2429/2500$),

we obtain the rigorous enclosure
$$K^* \in \left[\frac{2429}{2500},\; \frac{32603499}{33554432}\right] = \big[0.9716,\; 0.9716599881649017333984375\big]$$
of width $< 6.00 \times 10^{-5}$. In particular, $K^* < 0.97166 < 0.9718$, answering the open range question in the negative across $[0.9718, 63/64]$ and eliminating $99.53\%$ of the published gap $[0.9716, 63/64]$ (reducing the distance to Greene's numerical threshold $K_G \approx 0.971635406$ to $2.46 \times 10^{-5}$).

Only the upper endpoint $32603499/33554432$ is certified by `run.py`; the lower endpoint $2429/2500$ is the published bound of Figueras, Haro & Luque (2017), and the range $K \ge 63/64$ is the published bound of MacKay & Percival (1985).

---

## 2. Mathematical Proof of the Exclusion Criterion

### Theorem 1 (Symmetry Reduction to $\theta = \pi$, $p \in [0, \pi]$)
The cylinder maps $V(\theta, p) = (\theta, p + 2\pi)$ and $S(\theta, p) = (-\theta, -p)$ commute with $T_K$:
$$T_K(S(\theta, p)) = (-\theta - p - K\sin\theta,\; -p - K\sin\theta) = S(T_K(\theta, p)).$$
By Birkhoff's theorem, every RIC $\Gamma$ of $T_K$ is the graph $p = f(\theta)$ of a continuous (in fact Lipschitz) $2\pi$-periodic function $f : \mathbb{R} \to \mathbb{R}$. Applying $V^m$ for a suitable integer $m$ shifts $f(\pi)$ into $[-\pi, \pi]$; if $f(\pi) < 0$, applying $S$ yields another RIC $S(\Gamma)$ intersecting $\theta = \pi$ at $-f(\pi) \in (0, \pi]$. Consequently, if $T_K$ has any RIC, it has a RIC passing through $(\pi, p_0)$ for some $p_0 \in [0, \pi]$.

### Theorem 2 (Derivative-Free One-Vector Converse-KAM Criterion on $\theta = \pi$)
Consider the reversing involution
$$R_0(\theta, p) = (2\pi - \theta,\; p + K\sin\theta),$$
which satisfies $R_0^2 = \mathrm{id}$, $R_0 \circ T_K \circ R_0 = T_K^{-1}$, and $R_0(\pi, p_0) = (\pi, p_0)$ for every $p_0 \in \mathbb{R}$.

Let $(\theta_n, p_n) = T_K^n(\pi, p_0)$ and let $(\xi_n, \eta_n) = DT_K^n(\pi, p_0)(1, K/2)$, defined by the linear recurrence
$$(\xi_0, \eta_0) = \left(1,\; \frac{K}{2}\right), \qquad \eta_{n+1} = \eta_n + K\cos(\theta_n)\,\xi_n, \qquad \xi_{n+1} = \xi_n + \eta_{n+1}.$$
**Claim:** If $\xi_n \le 0$ for some integer $n \ge 1$, then $T_K$ has no RIC passing through $z_0 = (\pi, p_0)$.

**Proof (no $C^1$ assumption on $\Gamma$).** Suppose for contradiction that a RIC $\Gamma = \{(\theta, f(\theta))\}$ passes through $z_0 = (\pi, p_0)$. Then $R_0(\Gamma)$ is also a RIC through $z_0$, since $T_K(R_0(\Gamma)) = R_0(T_K^{-1}(\Gamma)) = R_0(\Gamma)$ and $R_0$ maps continuous $2\pi$-periodic graphs to continuous $2\pi$-periodic graphs $\tilde\Gamma = \{(\theta, \tilde f(\theta))\}$ with $\tilde f(\pi - \varepsilon) = f(\pi + \varepsilon) - K\sin\varepsilon$.

Because the lifts $\widetilde{T}_K$ and $\widetilde{T}_K^{-1}$ preserve cyclic order on any RIC graph, for every $\varepsilon > 0$ we have $\theta_1(\pi + \varepsilon) > \theta_1(\pi)$ and $\theta_{-1}(\pi + \varepsilon) > \theta_{-1}(\pi)$, which yields the uniform finite-secant bounds
$$-1 - K \le q_+(\varepsilon) := \frac{f(\pi + \varepsilon) - f(\pi)}{\varepsilon} \le 1.$$
Meanwhile, the left secant slope of $R_0(\Gamma)$ at $\pi$ satisfies
$$q_-^{R_0}(\varepsilon) := \frac{\tilde f(\pi) - \tilde f(\pi - \varepsilon)}{\varepsilon} = \frac{K\sin\varepsilon}{\varepsilon} - q_+(\varepsilon).$$
By compactness, choose a sequence $\varepsilon_j \to 0^+$ along which $q_+(\varepsilon_j) \to s \in [-1 - K, 1]$. Then $q_-^{R_0}(\varepsilon_j) \to K - s$, so $\min(s, K - s) \le K/2$. Replacing $\Gamma$ by $R_0(\Gamma)$ if $K - s < s$, we obtain a RIC $\Gamma^* \in \{\Gamma, R_0(\Gamma)\}$ through $z_0$ and a sequence of points $z_j \in \Gamma^*$ converging to $z_0$ from one side such that the normalized secant vector converges to $v_0 = (1, s_0)$ with $s_0 \le K/2$.

Since $\widetilde{T}_K^n$ is real-analytic and strictly order-preserving in the first coordinate along $\Gamma^*$, the forward tangent iterates $v_n = (u_n, w_n) := DT_K^n(z_0) v_0$ satisfy $u_n \ge 0$ for all $n \ge 0$. In fact, $u_n > 0$ strictly for every $n \ge 0$: if $u_n = 0$ for some $n \ge 1$, then $0 \le u_{n+1} = u_n + w_n + K\cos(\theta_n)u_n = w_n$, while $0 = u_n = u_{n-1} + w_n$ with $u_{n-1} \ge 0$ forces $u_{n-1} = w_n = 0$, hence $v_n = (0, 0)$, contradicting $\det DT_K^n = 1$ and $v_0 \ne 0$.

Area preservation ($\det DT_K = 1$) gives for every $n \ge 1$:
$$\det\big(v_n,\, (\xi_n, \eta_n)\big) = u_n \eta_n - w_n \xi_n = \det\big(v_0,\, (1, K/2)\big) = \frac{K}{2} - s_0 \ge 0.$$
Using $w_n = u_n - u_{n-1}$ and $\eta_n = \xi_n - \xi_{n-1}$ simplifies this to the exact identity
$$u_{n-1} \xi_n - u_n \xi_{n-1} = \frac{K}{2} - s_0 \ge 0 \qquad (\forall n \ge 1).$$
Now let $n \ge 1$ be the least index such that $\xi_n \le 0$. Since $\xi_0 = 1 > 0$, we have $\xi_{n-1} > 0$. Together with $u_{n-1} > 0$, $u_n > 0$, and $\xi_n \le 0$, this forces $u_{n-1}\xi_n - u_n\xi_{n-1} < 0$, a contradiction. $\square$

*(Remark: $\xi_{n+1}$ equals $2^{-n} \det H_{[-n, n]}^{\mathrm{even}}$ for the palindromic tridiagonal action Hessian $H_{k,k} = 2 + K\cos\theta_k$, $H_{k,k\pm 1} = -1$, so this single-vector criterion is algebraically equivalent to the sharpest two-sided palindromic Sturm/Jacobi obstruction on $\theta_0 = \pi$ while avoiding cancellation between $a_n$ and $b_n$.)*

---

## 3. Domain Covering & Ridge-Sheared Dyadic Tree

Near Greene's threshold, the golden cantorus intersection $p_G(K)$ with $\theta = \pi$ drifts linearly with slope $dp_G/dK \approx 0.120605$. We introduce the exact dyadic shear slope
$$s = \frac{247}{2048} = 0.12060546875$$
and partition $[32603499/33554432,\, 63/64]$ into $67$ exact dyadic $K$-slices $[K_i, K_{i+1}]$ with endpoints $K_i = m_i / 2^{26}$ (checked in exact `fractions.Fraction` arithmetic). On each slice with midpoint $K_c$ and half-width $h_K$, the sheared coordinate $u = p_0 - s(K - K_c)$ maps $[0, \pi] \times [K_i, K_{i+1}]$ strictly inside $[-1/16, 51/16] \times [K_i, K_{i+1}]$ (verified in exact `Fraction` and 60-digit `mpmath.iv` arithmetic: $-1/16 \le -s h_K$ and $\pi_{\mathrm{hi}} + s h_K \le 51/16$).

Each slice's $u$-interval $[-1/16, 51/16]$ is initially partitioned into $208$ exact dyadic roots of width $1/64$. A compact embedded base85/zlib 2-bit-per-node pre-order tree (`168,560` nodes, `14.04 KB`) acts purely as an **untrusted refinement guide**:
- `0`: verify leaf with Tier 2;
- `1`: verify leaf with Tier 3;
- `2`: bisect $[u_{\mathrm{lo}}, u_{\mathrm{hi}}]$ at $m = \frac{1}{2}(u_{\mathrm{lo}} + u_{\mathrm{hi}})$ (asserting $u_{\mathrm{lo}} \le m \le u_{\mathrm{hi}}$);
- `3`: bisect $[K_{\mathrm{lo}}, K_{\mathrm{hi}}]$ at $K_m = \frac{1}{2}(K_{\mathrm{lo}} + K_{\mathrm{hi}})$ while re-centering $u$ on the left/right children by $\mp \frac{1}{2} s h_K$ using outward IEEE-754 `nextafter` bounds (`dn`/`up`), guaranteeing that the union of the two child parallelograms is a strict mathematical superset of the parent.

The verifier asserts that the pre-order traversal consumes all `168,560` nodes with zero missing or trailing nodes, yielding a verified complete cover of $[32603499/33554432,\, 63/64] \times [0, \pi]$ by `73,302` Tier-2 leaves and `17,946` Tier-3 leaves (`91,248` leaves total). For each leaf $[u_{\mathrm{lo}}, u_{\mathrm{hi}}] \times [K_{\mathrm{lo}}, K_{\mathrm{hi}}]$, the parameterization $K(v) = K_c + h_K v$, $p_0(u, v) = u_c + h_u u + s h_K v$ ($(u, v) \in [-1, 1]^2$) uses `up(max(c - lo, hi - c))` so the image is a proved superset of the leaf.

---

## 4. Jet-Rotated Lohner QR Taylor Models & Error Analysis

Standard fixed-frame Lohner QR suffers exponential $O(|d(u, v)| \cdot R_0)$ leakage from the expanding remainder component $R_0$ into the contracting component $R_1$ along multi-thousand-step near-critical orbits. We eliminate this leakage by representing both the state $(\theta_n, p_n)$ and tangent $(\xi_n, \eta_n)$ as bivariate Taylor models over $(u, v) \in [-1, 1]^2$ with a **$(u, v)$-dependent orthogonal Lohner frame**
$$Q_n(u, v) = Q_n^{(0)} \operatorname{Rot}\!\big(\phi_n(u, v)\big), \qquad Q_n^{(0)} = \begin{pmatrix} q_{00} & -q_{10} \\ q_{10} & q_{00} \end{pmatrix}.$$

At each step, $J_n(u, v) = J_n(0) + \Delta c_n(u, v) \begin{pmatrix} 1 & 0 \\ 1 & 0 \end{pmatrix}$, where $\Delta c_n(u, v) = K(v)\cos(\theta_n^{\mathrm{poly}}(u, v)) - K_c \cos\theta_{n,0}$. Choosing $Q_{n+1}^{(0)}$ from the first column of $J_n(0) Q_n^{(0)}$ zeroes the constant $(1,0)$ entry $r_{10}$, and updating the rotation polynomial $\phi_{n+1}(u, v)$ algebraically cancels:
- all $O(u, v)$ terms of $W_{10}(u, v)$ in **Tier 2** (degree-2 bivariate polynomial, degree-1 $\phi_n$, pure binary64), and
- all $O(u, v, u^2, uv, v^2)$ terms of $W_{10}(u, v)$ in **Tier 3** (degree-4 bivariate polynomial, degree-2 $\phi_n$, hybrid double-double center + binary64 higher-order terms).

Thus the leakage $W_{10}(u, v)$ is strictly $O(\|(u, v)\|^3) \sim 10^{-14}$ per step in Tier 3, enabling rigorous enclosures across $> 25{,}000$ iterations.

### Rigorous Floating-Point, Double-Double, and Trigonometric Error Control
1. **Zero `libm` trigonometric dependence:** At startup, `init_verified_constants()` computes $\pi$, $2\pi$, $\pi/128$, the 256-entry table $\{\sin(k\pi/128), \cos(k\pi/128)\}_{k=0}^{255}$, and Taylor coefficients in 60-digit `mpmath.iv`, explicitly asserting every double-double representation error is $< 10^{-30}$.
   - **Tier 2** evaluates $\sin/\cos$ via `f64_sincos_table` (range reduction modulo $\pi/128$ using two-part subtraction, degree-7/8 Taylor polynomial on $|r| \le 0.013$, explicit runtime guard rejecting any box with $|r| > 0.013$, truncation error $< 2 \times 10^{-23}$, total error $< 8u$).
   - **Tier 3** evaluates the center orbit $(\theta_0, p_0, \xi_0, \eta_0)$ in IEEE-754 binary64 **double-double arithmetic** using exact Knuth `TwoSum` and Dekker–Veltkamp `TwoProd` (requiring no FMA; underflow error $< 2^{-1022} \ll \text{TINY} = 10^{-300}$, overflow prevented by exact power-of-2 `np.ldexp` rescaling of $(\xi, \eta, S)$ whenever magnitude $> 10^8$). By Joldes, Muller & Popescu (2017), `dd_add` has relative error $\le 3.1 u^2$ and `dd_mul` has relative error $\le 7.1 u^2$ ($u = 2^{-53}$). `dd_sincos_checked` reduces modulo $\pi/128$ (explicit runtime guard $|r| \le 0.013$) and evaluates degree-11/12 Taylor polynomials (truncation error $< 5 \times 10^{-35}$, total error $< 4 \times 10^{-30} \ll \text{DD\_ERR} = 10^{-29}$).
2. **Exact inverse of $Q_{n+1}^{(0)}$:** Because $Q_{n+1}^{(0)}$ has exact negated off-diagonal entries, $(Q_{n+1}^{(0)})^{-1} = d^{-1} (Q_{n+1}^{(0)})^T$ with $d = nq_{00}^2 + nq_{10}^2$. Every step explicitly checks $|nq_{00}^2 + nq_{10}^2 - 1| \le 16u$ (rejecting any box violating it, requiring no trust in `sqrt` accuracy) and absorbs $d^{-1} \le 1 + 24u$ together with all matrix-product and cancellation rounding errors into the outward factor `pad = 1 + 128*u` plus additive `TINY = 1e-300`.
3. **Polynomial truncation and rounding:** All polynomial products (`d^2`, `d^3`, `d^4`, $K(v)\cdot\mathrm{sp}$, $K(v)\cdot\mathrm{cp}$, $K(v)\mathrm{cp}\cdot\xi$) bound degree-exceeding tails via exact degree-wise $\ell_1$ products and include explicit Higham rounding cushions ($\ge 16u \sum |a_i b_j|$) plus Lagrange Taylor remainders ($L^3/6$ in Tier 2, $L^5/120$ in Tier 3) and $\frac{1}{2}\rho^2$ remainder-nonlinearity bounds.
4. **Kill certification:** A leaf is certified only if `bad` is `False` (all guards satisfied, $D \le 0.4$, $|\phi| \le 0.4$, all values finite) and the outward-rounded upper bound $\xi_{\mathrm{hi}} \le 0$ (using exact concave-quadratic maximization in $u$ when $\xi_{uu} < 0$ plus conservative $\ell_1$ bounds on all other terms and the rotated remainder $r_\xi$).

---

## 5. Independent Verification Checks

Before submission, the implementation was independently stress-tested:
- **60-digit `mpmath.iv` table & trig audit:** All 256 table entries matched `mpmath.iv` within $2.74 \times 10^{-33}$; 1,000-point `f64_sincos_table` and `dd_sincos_checked` checks gave max errors $4.00u$ and $7.54 \times 10^{-32}$, respectively.
- **Symbolic & Monte Carlo $W_{10}$ verification:** SymPy confirmed exact symbolic vanishing of all degree $\le 2$ terms in $W_{10}(u, v)$; 100,000 exact trigonometric evaluations confirmed $|W_{10}(u, v)| \le W_{10,\mathrm{bound}}$ with max ratio $0.9773 \le 1$.
- **60-digit `mpmath` 9-point box enclosure check:** For sheared boxes on the golden cantorus ($K = 0.97170$ for 400 steps and $K = 0.97166$ for 1,000 steps), all 9 corner/midpoint/interior 60-digit `mpmath` orbits remained strictly inside the Tier-3 enclosures of both $\theta_n$ and $\xi_n$ at every step.
- **Negative control ($K = 0.97160 < K^*$):** On $[2.545180, 2.545185]$ at $K = 0.97160$ (where the golden RIC exists), both Tier 2 ($37/50$ boxes survived) and Tier 3 ($22/50$ boxes survived) refused to exclude the golden circle.
- **Single-core isolated replay:** `python -I run.py` with `OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1` completed in `159.3 s` (< 27% of the 600 s limit) using `< 200 MB` RAM and printed `{"interval": ["2429/2500", "32603499/33554432"]}`.

---

## 6. References

- R. S. MacKay and I. C. Percival, *Converse KAM: Theory and Practice*, Commun. Math. Phys. **98** (1985), 469–512. https://doi.org/10.1007/BF01209326
- I. Jungreis, *A method for proving that monotone twist maps have no invariant circles*, Ergodic Theory Dynam. Systems **11** (1991), 79–84. https://doi.org/10.1017/S0143385700006027
- J.-L. Figueras, À. Haro, and A. Luque, *Rigorous Computer-Assisted Application of KAM Theory: A Modern Approach*, Found. Comput. Math. **17** (2017), 1123–1193. https://arxiv.org/abs/1601.00084
- R. J. Lohner, *Enclosing the Solutions of Ordinary Initial and Boundary Value Problems*, in Computerarithmetic (1987), 255–286.
- T. J. Dekker, *A floating-point technique for extending the available precision*, Numer. Math. **18** (1971), 224–242.
- M. Joldes, J.-M. Muller, and V. Popescu, *Tight and Rigorous Error Bounds for Basic Building Blocks of Double-Word Arithmetic*, ACM Trans. Math. Softw. **44** (2017), Article 15.

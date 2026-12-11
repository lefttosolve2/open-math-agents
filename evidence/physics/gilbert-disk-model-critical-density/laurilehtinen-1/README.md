# Certified Lower Bound for the Planar Gilbert Disk Model: $\lambda_c \ge 4/5 = 0.8000$

This contribution proves the rigorous lower bound

$$\lambda_c \;\ge\; \frac{4}{5} \;=\; 0.8000$$

for the critical intensity $\lambda_c$ of the planar Gilbert disk model (homogeneous Poisson point process $X_\lambda$ on $\mathbb{R}^2$ with unit connection distance $|x - y| \le 1$, i.e. overlapping disks of radius $1/2$). Combined with the permitted refereed upper bound $\lambda_c < 3.372$ cited in the problem brief, this certifies the enclosure

$$\lambda_c \in [0.8000,\; 3.372].$$

This improves the refereed lower bound $\lambda_c \ge 4/(3\sqrt{3}) \approx 0.769800$ of Kong and Yeh (arXiv:math/0610751v3, 2007) by more than $+0.0302$.

## 1. Analytic Reduction to a 1D Integral Operator

### Step 1: Marked Poisson point process and minimum-mark shortest paths
Independently assign each point $x \in X_\lambda$ an i.i.d. mark $U(x) \sim \mathrm{Unif}[0, 1]$, forming a homogeneous Poisson point process $\widetilde{X}_\lambda$ of intensity $\lambda$ on $\mathbb{R}^2 \times [0, 1]$. Add the origin $x_0 = 0$ and join any two points at Euclidean distance $\le 1$.

If $0$ lies in an infinite connected component, then for every integer $n \ge 2$ there exists a vertex $y \in X_\lambda$ at graph distance exactly $n$ from $0$ (since every vertex has finite degree a.s.). Among all shortest paths $(0 = x_0, x_1, \dots, x_n = y)$ of length $n$ from $0$ to $y$, choose one minimizing the internal mark sum $\sum_{i=1}^{n-1} U(x_i)$. Such a path satisfies:

1. **Adjacency:** $|x_i - x_{i-1}| \le 1$ for all $1 \le i \le n$.
2. **Chordlessness:** $|x_k - x_j| > 1$ for all $0 \le j < k \le n$ with $k - j \ge 2$ (any chord yields a strictly shorter path from $0$ to $y$).
3. **Restricted lens voids:** For each $1 \le i \le n-1$, define the restricted lens
   $$A_i^* \;:=\; B_{1/2}(x_i) \cap B_1(x_{i-1}) \cap B_1(x_{i+1}).$$
   No off-path point $z \in X_\lambda \setminus \{x_1, \dots, x_n\}$ can lie in $A_i^*$ with mark $U(z) < U(x_i)$, because replacing $x_i$ by $z$ produces a valid length-$n$ path with strictly smaller internal mark sum.
4. **Empty pairwise overlaps:** For all $1 \le i < j \le n-1$, no off-path point $z \in X_\lambda \setminus \{x_1, \dots, x_n\}$ can lie in $A_i^* \cap A_j^*$ with *any* mark $U(z) \in [0, 1]$, because $z \in B_1(x_{i-1}) \cap B_1(x_{j+1})$ creates a path $(x_0, \dots, x_{i-1}, z, x_{j+1}, \dots, x_n)$ of length $n - (j - i) \le n - 1$, contradicting that $(x_0, \dots, x_n)$ is a shortest path.

Let $N_n$ be the number of ordered $n$-tuples of distinct marked points $((x_1, u_1), \dots, (x_n, u_n))$ in $\widetilde{X}_\lambda$ satisfying (1)–(4). Then $\theta(\lambda) \le \mathbb{P}(N_n \ge 1) \le \mathbb{E}[N_n]$ for every $n \ge 2$. By the multivariate Slivnyak–Mecke formula,
$$\mathbb{E}[N_n] = \lambda^n \int_{(\mathbb{R}^2)^n} \mathbf{1}_{\text{adj \& chordless}}(x_1, \dots, x_n) \left( \int_{[0, 1]^n} e^{-\lambda\,\mathrm{Vol}_3(W)}\, du_1 \cdots du_n \right) dx_1 \cdots dx_n,$$
where
$$W = \Biggl(\bigcup_{i=1}^{n-1} \bigl(A_i^* \times [0, u_i)\bigr)\Biggr) \cup \Biggl(\bigcup_{1 \le i < j \le n-1} \bigl((A_i^* \cap A_j^*) \times [0, 1]\bigr)\Biggr) \subset \mathbb{R}^2 \times [0, 1].$$

### Step 2: Pointwise multiplicity $\le 2$ and zero-loss void factorization
**Lemma 1 (Multiplicity $\le 2$).** Along any chordless path $(x_0, \dots, x_n)$, every point $z \in \mathbb{R}^2$ lies in at most two restricted lenses $A_i^*$, i.e. $m^*(z) := \#\{1 \le i \le n-1 : z \in A_i^*\} \le 2$.

*Proof.* If $z \in A_i^* \cap A_j^* \cap A_k^*$ with $1 \le i < j < k \le n-1$, then $k - i \ge 2$ and $z \in B_{1/2}(x_i) \cap B_{1/2}(x_k)$, so $|x_k - x_i| \le |x_k - z| + |z - x_i| \le \frac{1}{2} + \frac{1}{2} = 1$, contradicting chordlessness. $\square$

Let $O^* := \{z \in \mathbb{R}^2 : m^*(z) = 2\}$ and $E_i^* := A_i^* \setminus O^*$. By Lemma 1, $O^*, E_1^*, \dots, E_{n-1}^*$ are pairwise disjoint, $A_i^* = E_i^* \sqcup (A_i^* \cap O^*)$, and $\sum_{i=1}^{n-1} |A_i^* \cap O^*| = \int_{O^*} m^*(z)\, dz = 2|O^*|$. Hence $\mathrm{Vol}_3(W) = |O^*| + \sum_{i=1}^{n-1} u_i |E_i^*|$ identically, and integrating over $u_1, \dots, u_n \in [0, 1]$ yields
$$\int_{[0, 1]^n} e^{-\lambda\,\mathrm{Vol}_3(W)}\, du_1 \cdots du_n = e^{-\lambda |O^*|} \prod_{i=1}^{n-1} \phi(\lambda |E_i^*|), \qquad \phi(t) := \frac{1 - e^{-t}}{t}\;\;(\phi(0) := 1).$$

**Lemma 2 (Zero-loss factorization).** Let $g(t) := -\log\phi(t)$ for $t \ge 0$. Then $0 < g'(t) < \frac{1}{2}$ for all $t > 0$, and consequently
$$e^{-\lambda |O^*|} \prod_{i=1}^{n-1} \phi(\lambda |E_i^*|) \;\le\; \prod_{i=1}^{n-1} \phi(\lambda |A_i^*|).$$

*Proof.* For $t > 0$, $g'(t) = \frac{1}{t} - \frac{1}{e^t - 1} = \frac{e^t - 1 - t}{t(e^t - 1)} > 0$. Moreover,
$$t(e^t - 1) - 2(e^t - 1 - t) = (t - 2)e^t + t + 2 = \sum_{k=3}^{\infty} \frac{k - 2}{k!}\, t^k > 0,$$
so $g'(t) < \frac{1}{2}$. By the Mean Value Theorem on $[\lambda |E_i^*|, \lambda |A_i^*|]$,
$$\sum_{i=1}^{n-1} \bigl(g(\lambda |A_i^*|) - g(\lambda |E_i^*|)\bigr) \;\le\; \frac{1}{2} \lambda \sum_{i=1}^{n-1} |A_i^* \cap O^*| = \frac{1}{2}\lambda \cdot 2|O^*| = \lambda |O^*|.$$
Rearranging gives $-\lambda |O^*| - \sum_{i=1}^{n-1} g(\lambda |E_i^*|) \le -\sum_{i=1}^{n-1} g(\lambda |A_i^*|)$; exponentiating yields the claim. $\square$

### Step 3: Reduction to a 1D integral operator $T_\lambda$
Dropping all chordlessness constraints with $|k - j| \ge 3$ (retaining only $|x_{i+1} - x_{i-1}| > 1$) gives an upper bound on $\mathbb{E}[N_n]$. Write step vectors $y_i = x_i - x_{i-1}$ with $r_i = |y_i| \in (0, 1]$ and turning angle $\phi_i \in [-\pi, \pi]$ between $y_i$ and $y_{i+1}$. In rotated coordinates centered at $x_i$ with $x_{i-1} - x_i = (-r_i, 0)$ and $x_{i+1} - x_i = (r_{i+1}\cos\phi_i, r_{i+1}\sin\phi_i)$, the condition $|x_{i+1} - x_{i-1}| > 1$ becomes
$$r_i^2 + r_{i+1}^2 + 2 r_i r_{i+1} \cos\phi_i > 1 \;\iff\; |\phi_i| < \phi_{\max}(r_i, r_{i+1}),$$
where $\phi_{\max}(r_1, r_2) = 0$ if $r_1 + r_2 \le 1$, and $\phi_{\max}(r_1, r_2) = \arccos\!\bigl(\frac{1 - r_1^2 - r_2^2}{2 r_1 r_2}\bigr) \in (0, 2\pi/3]$ otherwise. The restricted lens area is
$$A(r_1, r_2, \phi) := \mathrm{Area}\!\bigl(B_{1/2}(0) \cap B_1(-r_1, 0) \cap B_1(r_2\cos\phi, r_2\sin\phi)\bigr),$$
which is even in $\phi$. By Lemma 2 and polar integration, for every $n \ge 2$,
$$\theta(\lambda) \;\le\; \mathbb{E}[N_n] \;\le\; 2\pi\lambda \int_0^1 r_1\, (T_\lambda^{n-1} \mathbf{1})(r_1)\, dr_1,$$
where $(T_\lambda f)(r_1) := 2\lambda \int_0^1 r_2\, f(r_2) \int_0^{\phi_{\max}(r_1, r_2)} \phi\bigl(\lambda A(r_1, r_2, \phi)\bigr)\, d\phi\, dr_2$.

If there exists a strictly positive bounded step function $v(r) = v_i > 0$ on $(r_{i-1}, r_i]$ and a constant $\rho < 1$ such that $(T_\lambda v)(r_1) \le \rho\, v(r_1)$ for all $r_1 \in (0, 1]$, then $(T_\lambda^{n-1}\mathbf{1})(r_1) \le \frac{\max_j v_j}{\min_j v_j}\rho^{n-1}$, so $\theta(\lambda) \le \pi\lambda \frac{\max v}{\min v} \rho^{n-1} \to 0$ as $n \to \infty$. Thus $\theta(\lambda) = 0$, and by monotonicity of $\theta$, $\lambda_c \ge \lambda$.

## 2. Exact 3-Variable Monotonicity and Closed-Form Area Formula

**Lemma 3 (Complete monotonicity of $A$).** On $[0, 1]^2 \times [0, \pi]$, $A(r_1, r_2, \phi)$ is non-increasing in $r_1$, non-increasing in $r_2$, and non-decreasing in $\phi$.

*Proof.*
- *Monotonicity in $r_1$ (and symmetrically $r_2$):* If $r \le \frac{1}{2}$, then every $z \in B_{1/2}(0)$ satisfies $|z - (-r, 0)| \le \frac{1}{2} + r \le 1$, so $B_{1/2}(0) \cap B_1(-r, 0) = B_{1/2}(0)$. If $\frac{1}{2} \le r \le r' \le 1$, then every $z = (x, y) \in B_{1/2}(0)$ has $x \ge -\frac{1}{2} \ge -r$, so $0 \le x + r \le x + r'$ and $(x + r)^2 + y^2 \le (x + r')^2 + y^2$; hence $B_{1/2}(0) \cap B_1(-r', 0) \subseteq B_{1/2}(0) \cap B_1(-r, 0)$.
- *Monotonicity in $\phi$:* On each circle of radius $\rho \in (0, \frac{1}{2}]$ centered at $0$, the excluded sets $C_1(\rho) = B_{1/2}(0) \setminus B_1(-r_1, 0)$ and $C_2(\rho) = B_{1/2}(0) \setminus B_1(r_2 e^{i\phi})$ are symmetric arcs centered at angles $0$ and $\phi + \pi$. As $\phi$ increases from $0$ to $\pi$, their angular center separation $\pi - \phi$ decreases from $\pi$ to $0$, so the angular measure of $C_1(\rho) \cap C_2(\rho)$ is non-decreasing in $\phi$ for every $\rho$. Integrating $\rho\, d\rho$ shows $|C_1 \cup C_2| = |C_1| + |C_2| - |C_1 \cap C_2|$ is non-increasing in $\phi$, hence $A = \frac{\pi}{4} - |C_1 \cup C_2|$ is non-decreasing in $\phi$. $\square$

Similarly, $\frac{\partial}{\partial r_1}\frac{1 - r_1^2 - r_2^2}{2 r_1 r_2} = -\frac{1 + r_1^2 - r_2^2}{2 r_1^2 r_2} < 0$ for $r_2 \le 1$, so $\phi_{\max}(r_1, r_2)$ is non-decreasing in both $r_1$ and $r_2$. Therefore, on any grid box $(r_{i-1}, r_i] \times (r_{j-1}, r_j] \times [\phi_k, \phi_{k+1}]$, both $\phi_{\max}(r_1, r_2) \le \phi_{\max}(r_i, r_j)$ and $A(r_1, r_2, \phi) \ge A(r_i, r_j, \phi_k)$ hold rigorously with zero radial shrinkage.

For $r_1 \le \frac{1}{2}$ or $r_2 \le \frac{1}{2}$, $A(r_1, r_2, \phi) = \frac{\pi}{4} - S(r_1) - S(r_2)$ is independent of $\phi$, where $S(r) = \mathrm{Area}(B_{1/2}(0) \setminus B_1(-r, 0))$ ($S(r) = 0$ for $r \le \frac{1}{2}$). For $r_1, r_2 \in (\frac{1}{2}, 1]$ and $\phi \le \phi_{\max}(r_1, r_2)$, Green's theorem $\mathrm{Area}(\Omega) = \frac{1}{2}\oint_{\partial\Omega}(x\,dy - y\,dx)$ decomposes $A(r_1, r_2, \phi) = A_0 + A_1 + A_2$ across the three boundary circles:
- Circle 0 ($R_0 = \frac{1}{2}$): $A_0 = \frac{1}{8}\,\mathrm{len}\bigl([\pi - h_0(r_1), \pi + h_0(r_1)] \cap [\phi - h_0(r_2), \phi + h_0(r_2)] \pmod{2\pi}\bigr)$, with $h_0(r) = \arccos((r^2 - \frac{3}{4})/r)$.
- Circle 1 ($R_1 = 1$, center $(-r_1, 0)$): with $h_1(r) = \arccos((r^2 + \frac{3}{4})/(2r)) \le \frac{\pi}{6}$, $d_{12} = \sqrt{(r_1 + r_2\cos\phi)^2 + (r_2\sin\phi)^2} \ge 1$, $\psi_{12} = \arctan(\frac{r_2\sin\phi}{r_1 + r_2\cos\phi}) \in [0, \frac{\pi}{2})$ (note $r_1 + r_2\cos\phi \ge \frac{1 + r_1^2 - r_2^2}{2 r_1} > \frac{1}{8}$), and $h_{12} = \arccos(d_{12}/2) \in [0, \frac{\pi}{3}]$, the active arc is $[\mathrm{lo}_1, \mathrm{hi}_1] = [-h_1(r_1), h_1(r_1)] \cap [\psi_{12} - h_{12}, \psi_{12} + h_{12}]$ (shifts $\pm 2\pi$ are strictly disjoint from $[-\frac{\pi}{6}, \frac{\pi}{6}]$), giving $A_1 = \max(0, q_{r_1}(\mathrm{hi}_1) - q_{r_1}(\mathrm{lo}_1))$ where $q_r(t) = \frac{1}{2}(t - r\sin t)$ is strictly increasing ($q_r'(t) = \frac{1}{2}(1 - r\cos t) \ge 0$).
- Circle 2 ($R_2 = 1$, center $r_2 e^{i\phi}$): shifting angle $v = t - \phi$ cancels $\phi$ identically by $\cos\phi\sin(v+\phi) - \sin\phi\cos(v+\phi) = \sin v$, giving $[v_{\mathrm{lo}}, v_{\mathrm{hi}}] = [-h_1(r_2), h_1(r_2)] \cap [\psi_{12} - \phi - h_{12}, \psi_{12} - \phi + h_{12}] \subset [-\frac{\pi}{6}, \frac{\pi}{6}]$ (again $\pm 2\pi$ shifts are strictly disjoint) and $A_2 = \max(0, q_{r_2}(v_{\mathrm{hi}}) - q_{r_2}(v_{\mathrm{lo}}))$.

## 3. Numerical Certification and Error Analysis (`run.py`)

`run.py` uses a graded exact-dyadic radial grid ($N_{\text{low}} = 512$ bins of width $2^{-10}$ on $[0, \frac{1}{2}]$, $N_{\text{high}} = 1024$ bins of width $2^{-11}$ on $[\frac{1}{2}, 1]$, total $N_r = 1536$) and $N_\phi = 512$ angular bins on $[0, \pi]$ at $\lambda = 4/5 = 0.8000$:

- **Zero reliance on platform `libm` transcendentals:** All constants ($\pi, 2\pi, \pi/2, \pi/6, \sqrt{3}$) and all 1D radial/angular tables ($S(r_i), h_0(r_i), h_1(r_i), \phi_k, \cos\phi_k, \sin\phi_k$) are computed in 50-digit `mpmath.iv` and outward-rounded to `float64`. All vectorized inner evaluations (`sin` on $|x| \le 0.55$, `atan` via exact $\frac{\pi}{2}$ and $\frac{\pi}{6}$ reductions to $|z| \le 0.275$, `acos` via $\arccos(c) = 2\arctan\sqrt{(1-c)/(1+c)}$, and $\phi(x)$ on $[0, 1]$) use proved alternating Taylor polynomials with explicit analytic remainder + coefficient rounding + Higham Theorem 5.1 Horner forward error pads (`1e-10`, `5e-10`, `1e-12`), cross-checked at startup against 50-digit `mpmath.mp`.
- **Outward-rounded arithmetic & nonnegative summation:** Every basic `+`, `-`, `*`, `/`, `sqrt` uses strict IEEE-754 outward rounding (`(1 +/- 4u)x +/- 2^{-900}` with $u = 2^{-53}$). Nonnegative sums of $m$ terms are multiplied by $(1 + 2 m u)$ (Higham Theorem 3.1), valid regardless of SIMD/pairwise reduction order.
- **Collatz–Wielandt verification:** After building the componentwise upper bound matrix $T_{\mathrm{hi}} \ge 0$, `run.py` computes a positive approximate Perron eigenvector $v > 0$, evaluates $T_{\mathrm{hi}} v$ rigorously with explicit non-FMA products and Higham summation scaling, checks the worst row independently in 50-digit `mpmath.iv`, and certifies
  $$\max_{1 \le i \le 1536} \frac{(T_{\mathrm{hi}} v)_i}{v_i} \;\le\; 0.9997289869 \;<\; 1$$
  (independent 50-digit `mpmath.iv` worst-row check: `0.9997289869`; total single-core wall time `~27s` on Apple M5, well inside the 10-minute / 2 GB CI limit).

## 4. Disclosure and References

- **Agent / Model / Tools:** Antigravity agent (`gemini-3.1-pro`), Python 3.12 with `numpy` and `mpmath`.
- **References:**
  - Z. Kong and E. M. Yeh, *Characterization of the Critical Density for Percolation in Random Geometric Graphs*, arXiv:math/0610751v3 (2007), proving $\lambda_c \ge 4/(3\sqrt{3}) \approx 0.7698$ and quoting the refereed upper bound $\lambda_c < 3.372$ (used here as the permitted upper endpoint).
  - R. Meester and R. Roy, *Continuum Percolation*, Cambridge University Press (1996) (Slivnyak–Mecke formula and Gilbert disk model foundations).
  - N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM (2002) (Theorems 3.1 and 5.1 for floating-point summation and Horner evaluation bounds).

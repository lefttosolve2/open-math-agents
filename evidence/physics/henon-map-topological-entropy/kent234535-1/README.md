# Certified Upper Bound on the Topological Entropy of the Classical Hénon Map

## Certified Result

For the classical Hénon map $H(x, y) = \left(1 + y - \frac{7}{5} x^2,\; \frac{3}{10} x\right)$ and its set $K$ of bounded full orbits, `run.py` certifies the rigorous rational enclosure

$$h_{\mathrm{top}}(H|_K) \in \left[0,\; 0.68373806\right] \quad (\text{natural logarithm}),$$

strictly improving upon the trivial $\log 2 \approx 0.69314718$ barrier by more than $0.009409$ (with exact multiplicative bound $\exp(h_{\mathrm{top}}(H|_K)) \le \frac{198127}{100000} = 1.98127 < 2$).

No floating-point computation is trusted in the certification: floating-point value iteration is used solely as an untrusted oracle to produce a candidate integer potential $\pi$, and every inequality of the proof is verified in exact rational (`fractions.Fraction`), overflow-checked exact `int64`, and rigorous interval-arithmetic (`mpmath.iv.log`) arithmetic.

---

## Proof Overview

The lower bound $h_{\mathrm{top}}(H|_K) \ge 0$ is immediate from the definition of topological entropy. By the Variational Principle,

$$h_{\mathrm{top}}(H|_K) = \sup_{\mu \in \mathcal{M}_{\mathrm{erg}}(H, K)} h_\mu(H),$$

where $\mathcal{M}_{\mathrm{erg}}(H, K)$ is the set of ergodic $H$-invariant Borel probability measures supported on $K$. The upper bound is established in five certified stages:

### 1. Devaney–Nitecki Bounding Box $K \subset S = [-2, 2] \times [-3/5, 3/5]$

For $H(x, y) = (1 + y - \frac{7}{5}x^2, \frac{3}{10}x)$ and $H^{-1}(x, y) = (\frac{10}{3}y, x - 1 + \frac{140}{9}y^2)$:

- **Backward escape**: If $|y| > \frac{3}{5}$ and $|x| \le \frac{10}{3}|y|$, then
  $$y_{-1} = x - 1 + \frac{140}{9}y^2 \ge \frac{140}{9}y^2 - \frac{10}{3}|y| - 1 > |y| + 2$$
  (since $\frac{140}{9}u^2 - \frac{13}{3}u - 3$ vanishes at $u = \frac{3}{5}$ and has strictly positive derivative $\frac{280}{9}u - \frac{13}{3} > 0$ for all $u \ge \frac{3}{5}$), and $|x_{-1}| = \frac{10}{3}|y| < \frac{10}{3}y_{-1}$. By induction, $y_{-n} \to +\infty$.
- **Forward escape**: Otherwise, if $(x, y) \notin S$, then $|x| > 2$ and $|y| \le \max(\frac{3}{5}, \frac{3}{10}|x|) < |x|$.
  - If $x < -2$, then $x' = 1 + y - \frac{7}{5}x^2 < 1 + |x| - \frac{7}{5}x^2 = x - (\frac{7}{5}x^2 + 2x - 1) < x - \frac{3}{5} < -2$ (since $\frac{7}{5}x^2 + 2x - 1 = \frac{3}{5}$ at $x = -2$ and increases as $x$ decreases), and $|y'| = \frac{3}{10}|x| < -x'$. By induction, $x_n \to -\infty$.
  - If $x > 2$, then $x' < 1 + x - \frac{7}{5}x^2 < -\frac{13}{5} < -2$ and $|y'| = \frac{3}{10}x < -x'$, entering the $x < -2$ escape cone in one step.

Thus every bounded full orbit satisfies $K \subset S = [-2, 2] \times [-3/5, 3/5]$.

### 2. Exact Rational Trapping Quadrilateral $H(Q) \subset \operatorname{int}(Q)$

Let $Q$ be Hénon's 1976 closed convex quadrilateral with exact rational vertices (in clockwise order):

$$\left(-\frac{133}{100},\; \frac{42}{100}\right),\quad \left(\frac{132}{100},\; \frac{133}{1000}\right),\quad \left(\frac{1245}{1000},\; -\frac{14}{100}\right),\quad \left(-\frac{106}{100},\; -\frac{5}{10}\right).$$

`certify_trapping_quadrilateral()` verifies in exact `Fraction` arithmetic that:
1. $Q$ is strictly convex ($L_k(v) > 0$ for the two non-adjacent vertices of each edge $k$), so $Q = \{z \in \mathbb{R}^2 : L_j(z) \ge 0\ \forall j\}$.
2. $H(0, 0) = (1, 0) \in \operatorname{int}(Q)$.
3. For all 16 pairs $(k, j) \in \{0,1,2,3\}^2$, the exact rational quadratic $t \mapsto L_j(H(\text{edge}_k(t)))$ is strictly positive on $t \in [0, 1]$ (with global minimum margin $\approx 2.751 \times 10^{-4} > 0$).

Since $H$ is a global diffeomorphism of $\mathbb{R}^2$, $H(\partial Q) \subset \operatorname{int}(Q)$ implies $H(Q) \subset \operatorname{int}(Q)$. Consequently, $H^{-1}(Q) \supset Q$, so for every ergodic $H$-invariant probability measure $\mu$ on $K$, $\mu(H^{-1}(Q) \triangle Q) = 0$ implies $\mu(Q) \in \{0, 1\}$.

### 3. Zero Entropy Outside $Q$ ($\mu(Q) = 0$)

For any ergodic $\mu$ with $\mu(Q) = 0$, $\mu$-a.e. point $z$ has its entire two-sided orbit in $S \setminus \operatorname{int}(Q)$ and is Poincaré-recurrent, hence lies in a non-trivial strongly connected component (SCC) of any finite closed-cell outer approximation of $H$ on $S \setminus \operatorname{int}(Q)$.

Using exact integer arithmetic (`exact_xy_image_indices`), `run_exact_scc_subdivision("outside_Q", levels=6)` refines $S \setminus \operatorname{int}(Q)$ to a $512 \times 256$ grid and certifies that **only 6 cells (in 2 tiny SCCs) survive**, and **every surviving cell satisfies $x \le -\frac{9}{8}$**.

On $\{x \le -\frac{9}{8}\}$, if two distinct points $z_0, w_0$ have their full orbits in $\{x \le -\frac{9}{8}\}$, let $(\Delta x_n, \Delta y_n) = H^n(z_0) - H^n(w_0)$. By the Mean Value Theorem,
$$\Delta x_{n+1} = \Delta y_n - 2a \xi_n \Delta x_n, \qquad \Delta y_{n+1} = b \Delta x_n,$$
with $\xi_n \le -\frac{9}{8}$, so $-2a\xi_n \ge \frac{14}{5}\cdot\frac{9}{8} = \frac{63}{20} = 3.15 > 3$:
- If $|\Delta x_n| \ge |\Delta y_n|$ and $\Delta x_n \ne 0$, then $|\Delta x_{n+1}| \ge (3.15 - 1)|\Delta x_n| = 2.15|\Delta x_n|$ and $|\Delta y_{n+1}| = 0.3|\Delta x_n| < |\Delta x_{n+1}|$, so $|\Delta x_{n+k}| \ge 2.15^k |\Delta x_n| \to \infty$ (contradicting boundedness in $S$).
- If $|\Delta y_n| > |\Delta x_n|$, then stepping backward gives $\Delta x_{n-1} = \frac{10}{3}\Delta y_n$, and $|\Delta y_{n-1}| = |\Delta x_n + 2a\xi_{n-1}\Delta x_{n-1}| \ge (3.15\cdot\frac{10}{3} - 1)|\Delta y_n| = 9.5|\Delta y_n| > |\Delta x_{n-1}| = \frac{10}{3}|\Delta y_n|$, so $|\Delta y_{n-k}| \ge 9.5^k |\Delta y_n| \to \infty$ (again contradicting boundedness in $S$).

Hence $\{x \le -\frac{9}{8}\}$ contains at most one bounded full orbit (the exterior saddle fixed point $p_-$), so $h_\mu(H) = 0$ for every ergodic measure with $\mu(Q) = 0$.

### 4. Projective-Bundle Ruelle Upper Bound on $Q$ ($\mu(Q) = 1$)

For any ergodic $\mu$ with $\mu(Q) = 1$, $\mu(\bigcap_{n \in \mathbb{Z}} H^n(Q)) = 1$, and Poincaré recurrence implies $\mu$ is supported in the union $C_Q$ of the non-trivial SCCs of `inside_Q` (4,889 cells at $512 \times 256$, computed in exact integer/rational arithmetic).

Since $|\det DH| = \frac{3}{10} < 1$, the Lyapunov exponents of $\mu$ satisfy $\lambda_1(\mu) + \lambda_2(\mu) = \log(3/10) < 0$, so $\lambda_2(\mu) < 0$ whenever $\lambda_1(\mu) \ge 0$. By Ruelle's inequality,
$$h_\mu(H) \le \max(0, \lambda_1(\mu)).$$
By Oseledets' theorem (and Krylov–Bogolyubov on the compact projective bundle $C_Q \times \mathbb{R}P^1$), there exists an $\widehat{H}$-invariant Borel probability measure $\hat{\mu}$ on $C_Q \times \mathbb{R}P^1$ projecting to $\mu$ such that
$$\lambda_1(\mu) = \int_{C_Q \times \mathbb{R}P^1} \log \frac{\|DH(z) u\|_\infty}{\|u\|_\infty}\, d\hat{\mu}(z, [u]).$$

Discretizing $\mathbb{R}P^1$ into $2 M_{\mathrm{ang}} = 64$ exact rational segments on the $L_\infty$ unit square $S_\infty^1 = \{(1, t) : t \in [-1, 1]\} \cup \{(t, 1) : t \in [-1, 1]\}$ yields a finite directed graph $G_{\hat{H}}$ on $312{,}896$ nodes and $4{,}741{,}534$ edges, where every transition and every $L_\infty$ expansion upper bound $M(\alpha) = M_{\mathrm{num}}(\alpha) / D_M$ ($D_M = 10240$) is computed in exact `Fraction` arithmetic.

### 5. Exact `int64` Potential Certificate and Rigorous `mpmath.iv.log` Enclosure

Using floating-point value iteration as an untrusted oracle, we extract a strictly positive integer potential $\pi(\alpha) \in [1, 10^8]$ on all $312{,}896$ nodes, and verify in **exact overflow-checked `int64` arithmetic** (with explicit a priori upper bounds $< 2^{62}$ on all intermediate products) that for every edge $(\alpha \to \beta) \in G_{\hat{H}}$,

$$M_{\mathrm{num}}(\alpha) \cdot \pi(\beta) \cdot \Lambda_{\mathrm{den}} \;\le\; D_M \cdot \pi(\alpha) \cdot \Lambda_{\mathrm{num}},$$

with $\Lambda_{\mathrm{num}} = 198127$ and $\Lambda_{\mathrm{den}} = 100000$. Taking logarithms and integrating against $\hat{\mu}$ cancels the coboundary $\log \pi(\alpha) - \log \pi(\beta)$ (which is bounded, hence in $L^1(\hat{\mu})$), proving

$$h_\mu(H) \le \max(0, \lambda_1(\mu)) \le \log\left(\frac{198127}{100000}\right).$$

Finally, `mpmath.iv.log` at 50 decimal digits of precision certifies

$$\log\left(\frac{198127}{100000}\right) \le 0.68373806 < \log 2.$$

---

## Reproduction

```bash
python3 -I run.py
```

- **Dependencies**: Python 3 standard library, `numpy`, `mpmath` (offline, single-threaded).
- **Runtime**: ~26 seconds on 1 CPU, < 500 MB RAM.
- **Output (stdout)**: `{"interval": ["0", "0.68373806"]}`.

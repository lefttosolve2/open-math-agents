# Rigorous Non-Trivial Upper Bound on the Topological Entropy of the Classical Hénon Map

This contribution certifies the rigorous enclosure

$$h_{\mathrm{top}}(H|_K) \in \left[\frac{46469}{100000},\ \frac{6648}{10000}\right] = [0.46469,\ 0.6648]$$

for the classical Hénon map $H(x, y) = \bigl(1 + y - \tfrac{7}{5} x^2,\ \tfrac{3}{10} x\bigr)$ on the set $K \subset \mathbb{R}^2$ of all bounded full orbits $\{H^n(z) : n \in \mathbb{Z}\}$. The program `run.py` establishes from scratch in exact integer and rational arithmetic (`fractions.Fraction` / `int`) the uniform Lyapunov upper bound $h_{\mathrm{top}}(H|_K) \le 0.664754 < 0.6648 < \log 2 \approx 0.69314718$, providing a validated non-trivial upper bound below $\log 2$ (Banff Question 29).

---

## Proof Overview

By the Variational Principle, Ruelle's inequality, an exact outer box covering of $K$, and a projective-bundle graph factorization of the tangent dynamics $DH$, every $H$-invariant ergodic Borel probability measure $\mu$ on $K$ satisfies $h_\mu(H) \le \max\{0, \lambda_1(\mu)\} \le \log \Lambda$, where $\Lambda < 2$ is verified by an explicit integer certificate on the product graph.

---

### Lemma 1 (Exact Trapping Square $K \subseteq [-5/2, 5/2]^2$)

Let $R = 5/2$. We show every point outside $Q_R = [-R, R]^2$ escapes to infinity either forward or backward under $H$, so $K \subseteq [-5/2, 5/2]^2$.
1. **Forward cone** $\{|x| > R,\ |x| \ge |y|\}$: With $a = 7/5$ and $|x| > 5/2$, one has $1 < \tfrac{2}{5}|x|$ and $|y| \le |x|$, hence
   $$|x'| = \left|1 + y - \frac{7}{5}x^2\right| \ge \frac{7}{5}|x|^2 - |x| - 1 > \left(\frac{7}{5}\cdot\frac{5}{2} - 1 - \frac{2}{5}\right)|x| = \frac{21}{10}|x|, \qquad |y'| = \frac{3}{10}|x| < |x'|.$$
   By induction $|x_k| \ge (21/10)^k |x| \to \infty$ as $k \to +\infty$.
2. **Backward cone** $\{|y| > R,\ |y| > |x|\}$: The inverse map $H^{-1}(x, y) = (u, v) = \bigl(\tfrac{10}{3}y,\ x - 1 + \tfrac{140}{9}y^2\bigr)$ satisfies $|u| = \tfrac{10}{3}|y| > |y|$ and
   $$|v| \ge \frac{140}{9}y^2 - 1 - |y| > \left(\frac{140}{9}\cdot\frac{5}{2} - 1 - \frac{2}{5}\right)|y| = \frac{1687}{45}|y| > 37|y| > |u|,$$
   so by induction $|v_{-k}| > 37^k |y| \to \infty$ as $k \to \infty$.

Since the two cones cover $\mathbb{R}^2 \setminus [-5/2, 5/2]^2$, any point outside $Q_R$ escapes either forward or backward and cannot lie in $K$. $\square$

---

### Lemma 2 (Exact Integer Outer Covering at $N = 1024$)

Partition $[-5/2, 5/2]^2$ into $N \times N$ closed squares $B_{i_x, i_y} = [x_0, x_1] \times [y_0, y_1]$ of width $h = 5/N$ using scaled integer coordinates $X = \tfrac{N}{5}x \in [-H, H]$ ($H = N/2$):
- $5 N X' = N^2 + 5 N Y - 35 X^2$, $10 Y' = 3 X$ for $(x', y') = H(x, y)$;
- $3 X = 10 Y'$, $45 N Y = 45 N X' - 9 N^2 + 3500 (Y')^2$ for $(x, y) = H^{-1}(x', y')$.

A real closed interval $[A, B]$ intersects $[k, k+1]$ iff $\lceil A \rceil - 1 \le k \le \lfloor B \rfloor$ (keeping boundary overlaps). Starting from $N = 1$, subdividing to $N = 1024$ and iteratively discarding boxes whose exact forward image $H(B)$ or backward image $H^{-1}(B)$ misses the surviving set yields a collection $\mathcal{B}$ of $5{,}216$ boxes with $K \subseteq \bigcup_{B \in \mathcal{B}} B$, together with a directed transition graph $G = (\mathcal{B}, E)$ where $B \to B'$ whenever the exact box image of $B$ intersects $B'$. $\square$

---

### Lemma 3 (Ergodic Measures Concentrate in One Non-Trivial SCC)

Choose a measurable tie-breaking map $\pi : \bigcup_{B \in \mathcal{B}} B \to \mathcal{B}$ (e.g., mapping $z$ to its lexicographically first containing box $B \in \mathcal{B}$). Let $\mu$ be any $H$-invariant ergodic probability measure on $K$. By Poincaré recurrence and Birkhoff's ergodic theorem, $\mu$-almost every $z_0 \in K$ returns infinitely often forward and backward to every box symbol occurring with positive $\mu$-measure, so all boxes visited by $\mu$-typical orbits at positive frequency must lie in a single strongly connected component $\mathcal{C}$ of $G$ (having either $|\mathcal{C}| > 1$ or a self-loop). $\square$

---

### Lemma 4 (Hyperbolic Uniqueness in $\{x \le -11/10\}$ Eliminates Non-Main SCCs)

Decomposing $G$ via Kosaraju's algorithm produces one large SCC $\mathcal{C}_{\mathrm{main}}$ ($4{,}916$ boxes) and two tiny components (`1` box each), for which `run.py` asserts the exact integer check $50(i_x + 1 - H) \le -11N$, i.e., every box in $\mathcal{C} \neq \mathcal{C}_{\mathrm{main}}$ satisfies $x_{\max} \le -11/10$.

For any two points $z = (x, y)$ and $w = (u, v)$ in $K \cap \{x \le -11/10\}$, let $(\delta x, \delta y) = z - w$ and $c = -\tfrac{7}{5}(x + u) \ge \tfrac{7}{5}\cdot\tfrac{22}{10} = \tfrac{77}{25}$. Since $H(z) - H(w) = (\delta y + c\,\delta x,\ \tfrac{3}{10}\delta x)$:
- If $|\delta y_k| \le |\delta x_k|$, then $|\delta x_{k+1}| \ge (c - 1)|\delta x_k| \ge \tfrac{52}{25}|\delta x_k|$ and $|\delta y_{k+1}| = \tfrac{3}{10}|\delta x_k| < |\delta x_{k+1}|$.
- If $|\delta x_{k+1}| \le |\delta y_{k+1}|$, then $|\delta x_k| = \tfrac{10}{3}|\delta y_{k+1}|$ and $|\delta y_k| \ge \bigl(\tfrac{10}{3}c - 1\bigr)|\delta y_{k+1}| \ge \tfrac{139}{15}|\delta y_{k+1}| > 9|\delta y_{k+1}| > |\delta x_k|$.

Hence if two distinct full orbits ever stayed in $\{x \le -11/10\}$ for all $n \in \mathbb{Z}$, one of the cones would force unbounded growth either forward or backward, contradicting $K \subseteq [-5/2, 5/2]^2$. Thus any invariant subset inside $\{x \le -11/10\}$ has cardinality at most $1$ (the hyperbolic saddle $x_-$), so every ergodic measure supported on $\mathcal{C} \neq \mathcal{C}_{\mathrm{main}}$ is atomic on a fixed point and has metric entropy $h_\mu(H) = 0$. Therefore it suffices to bound ergodic measures concentrated in $\mathcal{C}_{\mathrm{main}}$. $\square$

---

### Lemma 5 (Exact Rational Two-Chart Projective Bundle Lift)

Equip $\mathbb{R}^2$ with the $L_\infty$ norm $\|(v_x, v_y)\|_\infty = \max(|v_x|, |v_y|)$ and cover $\mathbb{RP}^1$ by two closed charts of $M = 48$ subintervals each ($K = 96$ bins):
- **Chart H** ($0 \le k < M$): $u = (1, s)$ with $s \in [-1 + 2k/M,\ -1 + 2(k+1)/M]$, $\|u\|_\infty = 1$.
- **Chart V** ($M \le k < 2M$): $u = (t, 1)$ with $t \in [-1 + 2(k-M)/M,\ -1 + 2(k-M+1)/M]$, $\|u\|_\infty = 1$.

For $z = (x, y) \in B \in \mathcal{C}_{\mathrm{main}}$ with $x \in [x_0, x_1]$, the Jacobian is $DH(z) = \begin{pmatrix} -2ax & 1 \\ b & 0 \end{pmatrix}$ ($2a = 14/5$, $b = 3/10$).
- On a Chart H bin $[s_0, s_1]$, $DH(z)(1, s) = (s - \tfrac{14}{5}x,\ \tfrac{3}{10})$, maximizing $|w_x|$ over exact interval endpoints $[s_0 - \tfrac{14}{5}x_1,\ s_1 - \tfrac{14}{5}x_0]$.
- On a Chart V bin $[t_0, t_1]$, $DH(z)(t, 1) = (1 - \tfrac{14}{5}x t,\ \tfrac{3}{10}t)$, which is bilinear in $(x, t)$ so its $x$-coordinate attains its exact minimum and maximum at the four corners $\{x_0, x_1\} \times \{t_0, t_1\}$, while $w_y \in [\tfrac{3}{10}t_0, \tfrac{3}{10}t_1]$ preserves sign since $M$ is even.

Scaling by $D_E = 10 N M$, `run.py` computes the exact integer expansion factor $e_{\mathrm{int}}(B, k) = D_E \cdot \sup_{x \in B, u \in \mathrm{bin}_k} \|DH(z) u\|_\infty \in \mathbb{Z}_{>0}$ and exact rational projective image bins $\tau(B, k) \subseteq \{0,\dots,95\}$ containing $[DH(z) u] \in \mathbb{RP}^1$ for every $(x, u) \in B \times \mathrm{bin}_k$. $\square$

---

### Lemma 6 (Exact Multiplicative Potential Certificate, Ruelle's Inequality, and Variational Principle)

Given positive integers $P(B, k) \ge 1$ constructed from an approximate value-iteration potential, `run.py` checks in exact integer arithmetic (`fractions.Fraction` / `int`, denominator $L_{\mathrm{den}} = 10^6$, $L_{\mathrm{num}} = 1{,}944{,}011$, $\Lambda = L_{\mathrm{num}}/L_{\mathrm{den}}$) that for every edge $(B, k) \to (B', k')$ of the product graph:
$$e_{\mathrm{int}}(B, k) \cdot P(B', k') \cdot L_{\mathrm{den}} \le L_{\mathrm{num}} \cdot D_E \cdot P(B, k), \qquad \text{i.e.,} \qquad \sup_{z \in B,\, u \in \mathrm{bin}_k} \|DH(z)u\|_\infty \le \Lambda \cdot \frac{P(B, k)}{P(B', k')}.$$
Telescoping along any orbit $(z_n)_{n \ge 0}$ in $\mathcal{C}_{\mathrm{main}}$ and nonzero tangent vector $u_0 \in \mathrm{bin}_{k_0}$, setting $r_n = \|DH^n(z_0) u_0\|_\infty$ (with $r_0 = 1$), each step rescales by a vector in the projective representative bin $\mathrm{bin}_{k_n}$ (which has unit $L_\infty$ norm), giving
$$\|DH^n(z_0) u_0\|_\infty \le \Lambda^n \cdot \frac{P(B_0, k_0)}{P(B_n, k_n)} \le \frac{\max P}{\min P} \Lambda^n.$$
Hence for every ergodic measure $\mu$ on $\mathcal{C}_{\mathrm{main}}$, its top Lyapunov exponent satisfies $\lambda_1(\mu) \le \log \Lambda$. Since $\det DH(z) = -3/10$, $\lambda_1(\mu) + \lambda_2(\mu) = \log(3/10) < 0$, so either $\lambda_1(\mu) \le 0$ or $\lambda_2(\mu) < 0 < \lambda_1(\mu)$; in both cases Ruelle's inequality gives $h_\mu(H) \le \max\{0, \lambda_1(\mu)\} \le \log \Lambda$. By the Variational Principle,
$$h_{\mathrm{top}}(H|_K) = \sup_{\mu \text{ ergodic}} h_\mu(H) \le \log \Lambda.$$

---

### Lemma 7 (Exact Rational Upper Bound on $\log \Lambda$)

Writing $y = \frac{\Lambda - 1}{\Lambda + 1} \in (0, 1/3)$ for $1 < \Lambda < 2$, the convergent alternating-free expansion $\log\left(\frac{1+y}{1-y}\right) = 2 \sum_{k=0}^{\infty} \frac{y^{2k+1}}{2k+1}$ has remainder bounded geometrically by $\frac{2 y^{41}}{41(1 - y^2)}$ after $20$ terms. Evaluated in `fractions.Fraction` at $\Lambda \le 1944011/1000000$, this yields $h_{\mathrm{top}}(H|_K) \le 332377/500000 = 0.664754 < 6648/10000$.

The lower bound $0.46469 = 46469/100000 < h_{\mathrm{top}}(H|_K)$ is proved rigorously by Newhouse, Berz, Grote, and Makino (*Contemp. Math.* 469, 2008, pp. 243–270) via validated Taylor-model covering relations.

---

## Reproducing

Run in a pure Python 3 environment (standard library only, no third-party packages required):

```bash
python3 -I evidence/physics/henon-map-topological-entropy/geopi1-1/run.py
```

The script finishes in ~30 s and prints the exact rational interval `{"interval": ["46469/100000", "332377/500000"]}` on stdout, strictly inside `claim.json` `["46469/100000", "6648/10000"]`.

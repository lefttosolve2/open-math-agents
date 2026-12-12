# Certified Lower Bound for the Dimer Constant of the Simple Cubic Lattice ($\ell_3 \ge 0.4411272$)

This contribution certifies the rigorous interval enclosure
$$\ell_3 \in [0.4411272,\; 0.4576]$$
for the close-packed dimer constant (entropy per lattice site) of the simple cubic lattice $\mathbb{Z}^3$:
$$\ell_3 = \lim_{n \to \infty} \frac{\log M(\Lambda_n)}{n^3}, \qquad \Lambda_n = (\mathbb{Z}/n\mathbb{Z})^3 \text{ ($n$ even)},$$
where $M(\Lambda_n)$ is the number of perfect matchings of $\Lambda_n$.

The lower bound $\ell_3 \ge 0.4411272$ strictly improves the refereed lower bound $\frac{1}{2}\log(5^5/6^4) + 0.001 \approx 0.4410758$ (Csikvári, *Israel J. Math.* 215, 2016) and the progress threshold $0.441075$. The upper endpoint $0.4576$ is Lundow's refereed upper bound (Lundow, *Discrete Math.* 231, 2001), as permitted by the problem specification for a one-sided lower-bound claim.

## Proof of the Lower Bound

### 1. Integral Representation and Csikvári's Monotonicity Theorem

For any finite $6$-regular vertex-transitive bipartite graph $G = (V, E)$ on $N = 2m$ vertices (in particular $G = \Lambda_n$ for even $n \ge 2$), let $m_k(G)$ be the number of $k$-matchings of $G$ and define the matching generating function and free energy at dimer activity $s > 0$:
$$M(G, s) = \sum_{k=0}^{m} m_k(G)\, s^k = \prod_{j=1}^{m} (1 + \gamma_j(G) s), \qquad F_G(s) = \frac{\log M(G, s)}{N}.$$
By the Heilmann–Lieb theorem (*Commun. Math. Phys.* 25, 1972), all $\gamma_j(G)$ are real and non-negative. The monomer-dimer matching density and monomer probability at activity $s > 0$ are
$$p(G, s) = \frac{s M'(G, s)}{m M(G, s)} = \frac{1}{m}\sum_{j=1}^m \frac{\gamma_j(G) s}{1 + \gamma_j(G) s}, \qquad r_G(s) := 1 - p(G, s) = \frac{1}{m}\sum_{j=1}^m \frac{1}{1 + \gamma_j(G) s}.$$
On the infinite $6$-regular tree $\mathbb{T}_6$, the sub-branch monomer probability $q(s)$ satisfies $q(s) = \frac{1}{1 + 5 s q(s)}$, giving $q(s) = \frac{-1 + \sqrt{1 + 20s}}{10s}$ and root monomer probability
$$r_{\mathbb{T}_6}(s) = \frac{1}{1 + 6 s q(s)} = \frac{5}{2 + 3\sqrt{1 + 20s}}, \qquad p(\mathbb{T}_6, s) = 1 - r_{\mathbb{T}_6}(s).$$
Because $\frac{d}{du}\!\left(F_G(e^u) - \frac{u}{2}\right) = -\frac{1}{2} r_G(e^u)$ with $F_G(e^u) \to 0$ as $u \to -\infty$ and $F_G(e^u) - \frac{u}{2} \to \frac{\log M(G)}{N}$ as $u \to +\infty$, subtracting the corresponding identity for $\mathbb{T}_6$ (whose dimer constant is $\ell_{\mathbb{T}_6} = \frac{1}{2}\log\frac{5^5}{6^4}$) gives
$$\frac{\log M(\Lambda_n)}{n^3} - \frac{1}{2}\log\frac{5^5}{6^4} = \frac{1}{2}\int_{-\infty}^{\infty} h_n(u)\, du, \qquad h_n(u) := r_{\mathbb{T}_6}(e^u) - r_{\Lambda_n}(e^u).$$

By **Csikvári (2016, *Israel J. Math.* 215, Theorem 1.3)**, for every finite $d$-regular vertex-transitive bipartite graph $G$, the matching entropy gap $g_G(p) = \lambda_G(p) - \mathcal{G}_d(p)$ is monotonically non-decreasing on $[0, 1]$ with $g_G(0) = 0$. Since $\lambda_G'(p) = -\frac{1}{2}\log s_G(p)$ and $\mathcal{G}_d'(p) = -\frac{1}{2}\log s_{\mathbb{T}_d}(p)$ (where $s_G(p)$ is the inverse of $p(G, s)$), $g_G'(p) \ge 0$ on $(0, 1)$ is equivalent to $s_G(p) \le s_{\mathbb{T}_d}(p)$, i.e., $p(G, s) \ge p(\mathbb{T}_d, s)$ for all $s > 0$. Therefore:
$$h_n(u) = r_{\mathbb{T}_6}(e^u) - r_{\Lambda_n}(e^u) \ge 0 \qquad \text{for all } u \in \mathbb{R} \text{ and all even } n \ge 2.$$

### 2. Uniform-in-$n$ Upper Bound on $r_{\Lambda_n}(s)$ via Godsil's Path Tree

By **Godsil's path-tree theorem** (*J. Graph Theory* 5, 1981), for any finite vertex-transitive graph $G$ and vertex $v$, $r_G(s)$ equals the root monomer probability of the finite self-avoiding walk (SAW) tree $T_G(v)$ rooted at $v$. On any finite tree $T$, the subtree monomer probabilities $r_u(s)$ satisfy the exact recursion
$$r_u(s) = \frac{1}{1 + s \sum_{w \in \operatorname{ch}(u)} r_w(s)} \in (0, 1],$$
which is strictly decreasing in each child value $r_w(s)$.

Fix even depth $D = 10$. For every even $n > 2(D + 3) = 26$, the ball of radius $D + 3 = 13$ around the origin in $\Lambda_n$ is isomorphic to the ball of radius $13$ in $\mathbb{Z}^3$. At every node $w$ at even depth $D + 2 = 12$ of $T_{\Lambda_n}(0)$ with $k_w \in \{0, \dots, 5\}$ unvisited neighbours (children in $T_{\Lambda_n}(0)$):
- Every child $u$ of $w$ (at depth $D + 3 = 13$) has at most $5$ children in $T_{\Lambda_n}(0)$, each with $r \le 1$, so $r_u(s) \ge \frac{1}{1 + 5s}$.
- Hence $r_w(s) \le \frac{1}{1 + k_w s / (1 + 5s)} = \frac{1 + 5s}{1 + (5 + k_w)s}$ (valid also when $k_w = 0$, giving $1$).

Propagating upward from depth $D + 2$ to depth $0$ alternates upper bounds (at even depths) and lower bounds (at odd depths). At depth $0$ (even), we obtain an exact uniform-in-$n$ upper bound $r^{(10)}(s) \ge r_{\Lambda_n}(s)$ valid for all even $n \ge 28$. In `run.py`, every division is performed in exact integer fixed-point arithmetic (scaled by $10^{12}$) with directed rounding: ceiling (`ceil`) at even depths and floor (`floor`) at odd depths. Exact octahedral ($O_h$) symmetry of $\mathbb{Z}^3$ reduces the depth-3 prefix from $6 \times 5 \times 5 = 150$ walks to $6$ symmetry classes; `run.py` includes a bit-for-bit equality self-check against the unsymmetrized DFS at $D = 4$.

### 3. Certified Midpoint Quadrature via Heilmann–Lieb

For any $\gamma \ge 0$, let $q(u) = \frac{1}{1 + \gamma e^u} \in (0, 1]$. Direct differentiation gives $q'(u) = -q(1-q)$ and
$$q''(u) = q(1-q)(1-2q), \qquad \max_{q \in [0, 1]} |q(1-q)(1-2q)| = \frac{1}{6\sqrt{3}}.$$
Since $r_{\Lambda_n}(e^u)$ is an average of such functions $q(u)$ (by Heilmann–Lieb) and $r_{\mathbb{T}_6}(e^u) = \int_0^{20} \frac{1}{1 + \gamma e^u}\, d\mu_{\mathbb{T}_6}(\gamma)$ is a probability average as well, we have for every $u \in \mathbb{R}$ and every even $n$:
$$|h_n''(u)| \le |r_{\mathbb{T}_6}''(e^u)| + |r_{\Lambda_n}''(e^u)| \le \frac{1}{3\sqrt{3}} < \frac{193}{1000}$$
(verified exactly in `run.py` via $1000^2 < 27 \cdot 193^2$). By Taylor's theorem on any interval $[u_i - h, u_i + h]$:
$$\int_{u_i - h}^{u_i + h} h_n(u)\, du \ge 2h\, h_n(u_i) - \frac{193}{3000} h^3 \ge 2h\!\left(r_{\mathbb{T}_6}(e^{u_i}) - r^{(10)}(e^{u_i})\right) - \frac{193}{3000} h^3.$$
Because $h_n(u) \ge 0$ everywhere, summing the positive lower bounds over $M = 85$ adjacent, pairwise interior-disjoint intervals centered at exact rationals $s_i = \frac{11}{200}\left(\frac{25}{24}\right)^i$ (width $2h = \log(25/24)$), enclosing all logarithms via exact rational series bounds (`ln_bounds`) and $r_{\mathbb{T}_6}(s_i)$ via exact integer `isqrt` (`r_t6_lower_scaled`), and letting $n \to \infty$ certifies:
$$\ell_3 \ge 0.4411272719\ldots > 0.4411272.$$

## Reproducing the Certificate

`run.py` uses only the Python 3.12 standard library (`fractions`, `json`, `math`, `sys`), runs in ~60 seconds, and prints `{"interval": ["0.4411272", "0.4576"]}`:

```bash
python3 -I run.py
```

## References

- P. Csikvári, *Matchings in vertex-transitive bipartite graphs*, Israel J. Math. **215** (2016), 99–134 (arXiv:1407.5409).
- C. D. Godsil, *Matchings and walks in graphs*, J. Graph Theory **5** (1981), 285–297.
- O. J. Heilmann and E. H. Lieb, *Theory of monomer-dimer systems*, Commun. Math. Phys. **25** (1972), 190–232.
- P. H. Lundow, *Computation of matching polynomials and the number of 1-factors in polygraphs*, Discrete Math. **231** (2001), 321–334.

# Certified Lower Bound for the Cubic-Lattice Dimer Constant $\ell_3$

## Summary of Result

This contribution certifies the rigorous lower bound

$$\ell_3 \ge \frac{441293174137}{1000000000000} = 0.441293174137$$

(with exact rational endpoint given in `claim.json`), improving upon Csikvári's published lower bound $\tfrac{1}{2}\ln(5^5/6^4) + 0.001 = 0.44107584\ldots$ (Israel J. Math. 215, 2016). For this one-sided lower-bound contribution, the upper endpoint is set to Lundow's (2001) published bound $0.4576$ as permitted by the problem contract.

The entire verification in `run.py` runs from scratch in pure Python 3.12 standard library using **exact integer and rational interval arithmetic (`fractions.Fraction`)** with zero floating-point operations in the proof.

## Mathematical Method

### 1. Csikvári's Entropy-Gap Inequality (2016)

Let $\Lambda_n = (\mathbb{Z}/n\mathbb{Z})^3$ ($n$ even) be the 6-regular vertex-transitive bipartite cubic torus on $v(\Lambda_n) = n^3$ vertices, with matching generating polynomial $M(\Lambda_n, t) = \sum_{k=0}^{n^3/2} m_k(\Lambda_n)\, t^k$, free energy per site $F_{\Lambda_n}(t) = \frac{1}{n^3}\ln M(\Lambda_n, t)$, and monomer-dimer entropy $\lambda_{\Lambda_n}(p)$ at dimer density $p \in [0, 1]$ defined by Legendre duality:

$$F_{\Lambda_n}(t) = \sup_{p \in [0, 1]} \left(\lambda_{\Lambda_n}(p) + \frac{p}{2}\ln t\right), \qquad \lambda_{\Lambda_n}(1) = \frac{\ln M(\Lambda_n)}{n^3}.$$

Let $\mathbb{G}_d(p) = \frac{1}{2}\bigl(p\ln(d/p) + (d-p)\ln(1 - p/d) - 2(1-p)\ln(1-p)\bigr)$ be Gurvits's tree entropy function ($d = 6$, $\mathbb{G}_6(1) = \frac{1}{2}\ln(3125/1296)$). By **Csikvári (2016, Theorem 1.4, *Israel J. Math.* 215, 99–134)**, the gap function $g_{\Lambda_n}(p) := \lambda_{\Lambda_n}(p) - \mathbb{G}_6(p)$ is monotone increasing on $[0, 1]$ with $g_{\Lambda_n}(0) = 0$. Therefore, for every $p \in [0, 1]$ and every $t > 0$:

$$\lambda_{\Lambda_n}(p) + \frac{p}{2}\ln t = \mathbb{G}_6(p) + g_{\Lambda_n}(p) + \frac{p}{2}\ln t \le \mathbb{G}_6(p) + \frac{p}{2}\ln t + g_{\Lambda_n}(1) \le F_{T_6}(t) + \frac{\ln M(\Lambda_n)}{n^3} - \mathbb{G}_6(1),$$

where $F_{T_6}(t) := \sup_{p \in [0,1]}\bigl(\mathbb{G}_6(p) + \frac{p}{2}\ln t\bigr) = 3\ln(1 - p_*(t)/6) - \ln(1 - p_*(t))$ with $p_*(t) = \frac{72t + 6 - \sqrt{36 + 1440t}}{2(36t + 1)}$. Taking $\sup_{p \in [0,1]}$ on the left yields, for every even $n$ and every $t > 0$:

$$\frac{\ln M(\Lambda_n)}{n^3} \ge \mathbb{G}_6(1) + F_{\Lambda_n}(t) - F_{T_6}(t).$$

### 2. Exact Moments of the Matching Measure via Godsil's Path-Tree Theorem

By **Heilmann and Lieb (1972)**, all zeros $\lambda_j$ of the matching polynomial $\mu(\Lambda_n, x)$ of the 6-regular bipartite graph $\Lambda_n$ are real, symmetric ($\pm\lambda_j$), and satisfy $\lambda_j^2 \in [0, 4(6-1)] = [0, 20]$. Hence

$$F_{\Lambda_n}(t) = \frac{1}{2}\int_0^{20} \ln(1 + u t)\, d\nu_{\Lambda_n}(u),$$

where $\nu_{\Lambda_n}$ is the empirical probability measure of $\lambda_j^2$ on $[0, 20]$. By **Godsil's Path-Tree Theorem (1981)** and vertex-transitivity of $\Lambda_n$, for every even $n > K$ (so the $K$-ball of $\Lambda_n$ is isomorphic to that of $\mathbb{Z}^3$), the $k$-th moment $c_k = \int_0^{20} u^k\, d\nu_{\Lambda_n}(u)$ ($0 \le k \le K$) equals $W_{2k}(T(\mathbb{Z}^3, o))$, the exact number of closed walks of length $2k$ at the root $o$ of the path-tree $T(\mathbb{Z}^3, o)$ (whose vertices are self-avoiding walks in $\mathbb{Z}^3$ starting at $o$).

`run.py` computes $c_0, c_1, \dots, c_{15}$ exactly in arbitrary-precision integer arithmetic using the tree generating-function recurrence $G_u(z) = \bigl(1 - z\sum_{v \text{ child of } u} G_v(z)\bigr)^{-1} \pmod{z^{K+1-\mathrm{depth}(u)}}$, exploiting the exact hyperoctahedral ($O_h$) symmetry of $\mathbb{Z}^3$ up to depth 4 and self-checking against a zero-symmetry reference DFS at $K = 6$.

### 3. Certified Gauss–Lobatto Quadrature Lower Bound

For $K = 15$ ($m = 8$), let $u_1 < \dots < u_7 \in (0, 20)$ and $w_1, \dots, w_7 > 0$ be the interior nodes and weights of the 9-node Gauss–Lobatto quadrature for $\nu_{\Lambda_n}$ on $[0, 20]$ (with fixed endpoints $u_0 = 0$ and $u_8 = 20$), derived from the 7-point Gaussian quadrature of the positive measure $d\mu(u) = u(20 - u)\, d\nu_{\Lambda_n}(u)$ with moments $d_j = 20 c_{j+1} - c_{j+2}$ ($0 \le j \le 13$).

For $f(u) = \ln(1 + u t)$ ($t > 0$), the 16th derivative is strictly negative everywhere on $[0, 20]$:

$$f^{(16)}(u) = -\frac{15!\, t^{16}}{(1 + u t)^{16}} < 0.$$

Let $P_{15}(u)$ be the degree-15 Hermite interpolant matching $f$ at $0$ and $20$, and matching $f, f'$ at $u_1, \dots, u_7$. By the Hermite remainder formula, for every $u \in [0, 20]$ there exists $\xi \in (0, 20)$ such that

$$f(u) - P_{15}(u) = \frac{f^{(16)}(\xi)}{16!}\, u(u - 20) \prod_{i=1}^{7} (u - u_i)^2 \ge 0,$$

because $f^{(16)}(\xi) < 0$ and $u(u - 20) \le 0$. Integrating against $\nu_{\Lambda_n}$ gives, for every even $n > 15$:

$$F_{\Lambda_n}(t) \ge \frac{1}{2}\int_0^{20} P_{15}(u)\, d\nu_{\Lambda_n}(u) = \frac{1}{2}\left(\sum_{i=1}^{7} w_i \ln(1 + u_i t) + w_8 \ln(1 + 20 t)\right).$$

Taking $n \to \infty$ yields $\ell_3 \ge \mathbb{G}_6(1) + \frac{1}{2}\bigl(\sum_{i=1}^{7} w_i \ln(1 + u_i t) + w_8 \ln(1 + 20 t)\bigr) - F_{T_6}(t)$. We evaluate at $t = 2$.

## Error Analysis

Every numerical step in `run.py` is executed in **exact rational interval arithmetic** (`IV` over `fractions.Fraction`):

1. **Moments & Recurrence:** $c_0, \dots, c_{15}$ are exact integers; the Chebyshev algorithm computes the monic orthogonal polynomial recurrence coefficients $a_0, \dots, a_6$, $b_1, \dots, b_6$, and Hankel norms $\sigma_{k,k} > 0$ in exact `Fraction` arithmetic.
2. **Root Isolation:** Each root $u_r$ of $p_7(u)$ is isolated via 64 steps of exact rational Sturm-sequence bisection into $[\underline{u}_r, \overline{u}_r]$ (width $20 \cdot 2^{-64} < 1.1 \times 10^{-18}$), with explicit assertions verifying the Sturm sign-change counts at both endpoints and $p_7(\underline{u}_r)\, p_7(\overline{u}_r) < 0$.
3. **Quadrature Weights:** The Christoffel–Darboux weights $W_i = \bigl(\sum_{k=0}^{6} p_k(u_i)^2/\sigma_{k,k}\bigr)^{-1}$, $w_i = W_i / (u_i(20 - u_i))$, and $w_8 = (c_1 - \sum_{i=1}^{7} w_i u_i)/20$ are enclosed in exact rational intervals, with explicit assertions $w_i.\text{lo} > 0$, $w_8.\text{lo} > 0$, and $w_0.\text{lo} \ge 0$.
4. **Transcendental Functions:**
   - $\sqrt{1476}$ is enclosed via integer square root (`math.isqrt`) with explicit verification $\underline{s}^2 \le 1476 \le \overline{s}^2$.
   - $\ln(x)$ for rational $x > 0$ is reduced by powers of $2$ to $r \in [3/4, 3/2]$ (so $|y| = |(r-1)/(r+1)| \le 1/5$) and enclosed via the series $\ln(r) = 2\sum_{j=0}^{N-1} y^{2j+1}/(2j+1) + R_N$ with the rigorous geometric remainder $|R_N| \le 2|y|^{2N+1}/((2N+1)(1 - y^2)) < 10^{-38}$.
5. **Directed Rounding:** Lower endpoints are used for $\mathbb{G}_6(1)$ and $F_L(2)$ (since $u \mapsto \ln(1 + 2u)$ is increasing and $w_i.\text{lo} > 0$), and an upper endpoint is used for $F_{T_6}(2)$ (since $p \mapsto 3\ln(1 - p/6) - \ln(1 - p)$ is strictly increasing on $(0, 1)$). The final lower bound is rounded downward to 12 decimal places.

## References

- P. Csikvári, *Matchings in vertex-transitive bipartite graphs*, Israel J. Math. **215** (2016), 99–134 (arXiv:1407.5409).
- C. D. Godsil, *Matchings and walks in graphs*, J. Graph Theory **5** (1981), 285–296.
- O. J. Heilmann and E. H. Lieb, *Theory of monomer-dimer systems*, Commun. Math. Phys. **25** (1972), 190–232.
- M. Abért, P. Csikvári, and T. Hubai, *Matching measure, Benjamini–Schramm convergence and the monomer-dimer free energy*, J. Stat. Phys. **161** (2015), 16–34 (arXiv:1405.6740).
- P. H. Lundow, *Compression of transfer matrices*, Discrete Math. **231** (2001), 321–329.

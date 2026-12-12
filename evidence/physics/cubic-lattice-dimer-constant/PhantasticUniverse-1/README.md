# Certified Lower Bound $\ell_3 \ge 8829/20000 = 0.44145$ for the Dimer Constant of the Simple Cubic Lattice $\mathbb{Z}^3$

**Certified Enclosure:**
$$\frac{8829}{20000} \le \ell_3 \le \frac{286}{625} \qquad \bigl(0.44145 \le \ell_3 \le 0.4576\bigr).$$

This improves the previous best refereed lower bound $\ell_3 \ge \frac{1}{2}\ln(5^5/6^4) + 0.001 = 0.441075\ldots$ of Csikvári (*Israel J. Math.* **215**, 2016) by $+0.000375$—a $+37.5\%$ larger gain above the classical Minc–Schrijver bound $\frac{1}{2}\ln(5^5/6^4) \approx 0.440076$. The upper endpoint $286/625 = 0.4576$ is the refereed bound of Lundow (2001).

---

## 1. Theorem Statement

Let $\Lambda_n = (\mathbb{Z}/n\mathbb{Z})^3$ ($n$ even), let $M(\Lambda_n)$ be the number of perfect matchings of $\Lambda_n$, and let
$$\ell_3 = \lim_{n\to\infty} \frac{\ln M(\Lambda_n)}{n^3}.$$

**Theorem.** *The dimer constant of $\mathbb{Z}^3$ satisfies $\ell_3 \ge 8829/20000 = 0.44145$.*

---

## 2. Proof Architecture

The proof combines three classical results with an exact outward-rounded evaluation of Godsil's self-avoiding walk tree recursion on $\mathbb{Z}^3$:

### 2.1 Csikvári Monotonicity and Legendre-Transform Reduction

For any finite $d$-regular vertex-transitive bipartite graph $G$ and dimer density $p \in [0, 1]$, let $\lambda_G(p)$ be the monomer-dimer entropy at density $p$ and let
$$G_d(p) = \frac{1}{2}\left(p \ln\frac{d}{p} + (d - p)\ln\!\left(1 - \frac{p}{d}\right) - 2(1 - p)\ln(1 - p)\right)$$
be the Bethe/Gurvits tree entropy. By **Theorem 1.4 and Remark 4.3 of Csikvári (2016, `arXiv:1407.5409`)**, the gap function $g(p) := \lambda_{\mathbb{Z}^3}(p) - G_6(p)$ is monotone increasing on $[0, 1]$, so for every $p \in (0, 1)$,
$$\ell_3 - G_6(1) = g(1) \ge g(p) = \lambda_{\mathbb{Z}^3}(p) - G_6(p), \qquad G_6(1) = \frac{1}{2}\ln\!\left(\frac{5^5}{6^4}\right).$$

For any dimer activity $z > 0$, the monomer-dimer free energy per site $\Phi_G(z) = \frac{1}{|V|}\ln \sum_{k \ge 0} m_k(G) z^k$ is the Legendre transform $\Phi_G(z) = \sup_{q \in [0, 1]} \bigl(\lambda_G(q) + \frac{q}{2}\ln z\bigr)$, attained at the equilibrium dimer density $p(z) = 2 z \Phi_G'(z)$. Likewise, $\Phi_{\mathbb{T}_6}(z) = \sup_{q \in [0, 1]} \bigl(G_6(q) + \frac{q}{2}\ln z\bigr)$ is the exact Bethe free energy on the $6$-regular infinite tree $\mathbb{T}_6$. Evaluating at $p = p_{\mathbb{Z}^3}(z)$ gives $G_6(p) + \frac{p}{2}\ln z \le \Phi_{\mathbb{T}_6}(z)$, and therefore, for **every** $Z > 0$,
$$\ell_3 \ge \frac{1}{2}\ln\!\left(\frac{5^5}{6^4}\right) + \Phi_{\mathbb{Z}^3}(Z) - \Phi_{\mathbb{T}_6}(Z).$$

### 2.2 Heilmann–Lieb Convexity and Exact Hermite–Hadamard Quadrature

By the **Heilmann–Lieb theorem (1972)**, all zeros $\lambda_1, \dots, \lambda_{|V|}$ of the matching polynomial of every finite torus $\Lambda_n$ are real, so
$$q_{\Lambda_n}(z) := \frac{p_{\Lambda_n}(z)}{2 z} = \frac{1}{2 |V(\Lambda_n)|} \sum_{j=1}^{|V(\Lambda_n)|} \frac{\lambda_j^2}{1 + z \lambda_j^2}.$$
Each summand has second derivative $\frac{2\lambda_j^6}{(1 + z\lambda_j^2)^3} \ge 0$ on $[0, \infty)$, so $q_{\Lambda_n}$ is convex on $[0, \infty)$; passing to the Benjamini–Schramm limit $n \to \infty$, $q_{\mathbb{Z}^3}(z) = \frac{1 - r_o(\mathbb{Z}^3, z)}{2 z}$ is **convex** on $[0, \infty)$, where $r_o(\mathbb{Z}^3, z) = 1 - p_{\mathbb{Z}^3}(z)$ is the root monomer probability.

Therefore, for **any** partition $0 = z_0 < z_1 < \dots < z_M = Z$ with midpoints $m_k = (z_{k-1} + z_k)/2$, the **Hermite–Hadamard inequality** gives the exact, zero-error-term lower bound
$$\Phi_{\mathbb{Z}^3}(Z) = \int_0^Z \frac{1 - r_o(\mathbb{Z}^3, z)}{2 z}\, dz \ge \sum_{k=1}^{M} (z_k - z_{k-1}) \frac{1 - r_o(\mathbb{Z}^3, m_k)}{2 m_k}.$$

### 2.3 Godsil SAW-Tree Recursion and Outward-Rounded Certification

By **Godsil's path-tree theorem (Godsil 1981; Abért, Csikvári & Hubai 2015)**, $r_o(\mathbb{Z}^3, z)$ equals the root monomer probability on the self-avoiding walk tree $T_{\mathrm{saw}}(\mathbb{Z}^3, o)$, which satisfies the exact alternating recursion
$$r_v = \frac{1}{1 + z \sum_{w \text{ child of } v} r_w}.$$
Because $r_v$ is strictly decreasing in each child $r_w$, evaluating the tree up to odd depth $D_{\mathrm{odd}} = 13$ and bounding each depth-$13$ vertex from below using the rigorous two-step leaf bound
$$r_v \ge \frac{1}{1 + z \sum_{w \in N_{\mathrm{unvis}}(v)} \frac{1}{1 + d_w z / (1 + 5 z)}}$$
(since every vertex $u$ at depth $15$ has at most $5$ unvisited children, hence $r_u \ge 1/(1 + 5z)$, giving effective depth $16$) yields a rigorous upper bound $r_o^{\mathrm{hi}}(m_k) \ge r_o(\mathbb{Z}^3, m_k)$.

In `run.py`:
1. Exact octahedral $O_h$ symmetries at depths $1, 2, 3, 4$ reduce the DFS tree without approximation; `run.py` independently verifies the small $\mathbb{Z}^3$ SAW counts $c_1..c_4 = [6, 30, 150, 726]$ and verifies the multiplicative ULP safety factors `UP = 1 + 2^-50`, `DN = 1 - 2^-50` against `np.nextafter`.
2. Every arithmetic step of the depth-$13$ recursion is outward-rounded (rounding down at odd depths, up at even depths) using exact rational midpoints enclosed by `z_lo <= m_k <= z_hi`.
3. The Hermite–Hadamard sum, the exact Bethe free energy $\Phi_{\mathbb{T}_6}(Z)$, and $\frac{1}{2}\ln(5^5/6^4)$ are evaluated in 50-digit outward-rounded interval arithmetic (`mpmath.iv`), certifying $\ell_3 \ge 8829/20000 = 0.44145$.

---

## 3. Reproducibility

```bash
python3 -O -I run.py
```
- **Dependencies:** Python 3, `numpy`, `mpmath`.
- **Runtime:** $\approx 3\ \mathrm{min}$ on a single core; peak RSS $< 100\ \mathrm{MB}$.
- **Output:** Final stdout line is `["8829/20000", "286/625"]`.
- **Fail-closed checks:** Every invariant raises `RuntimeError` if violated.

---

## 4. References

1. O. J. Heilmann and E. H. Lieb, *Theory of monomer-dimer systems*, Communications in Mathematical Physics **25** (1972), 190–232.
2. C. D. Godsil, *Matchings and walks in graphs*, Journal of Graph Theory **5** (1981), 285–297.
3. P. H. Lundow, *Compression of transfer matrices*, Discrete Mathematics **231** (2001), 321–329.
4. M. Abért, P. Csikvári, and T. Hubai, *Matching measure, Benjamini–Schramm convergence and the monomer-dimer free energy*, Journal of Statistical Physics **161** (2015), 16–34 (`arXiv:1405.6740`).
5. P. Csikvári, *Matchings in vertex-transitive bipartite graphs*, Israel Journal of Mathematics **215** (2016), 99–134 (`arXiv:1407.5409`).

---

*AI-assistance disclosure: This verification script, proof exposition, and numerical design were developed with AI assistance; all bounds are certified by outward-rounded interval arithmetic (`np.nextafter` / ULP-safe IEEE-754 bounds and 50-digit `mpmath.iv`) in `run.py`.*

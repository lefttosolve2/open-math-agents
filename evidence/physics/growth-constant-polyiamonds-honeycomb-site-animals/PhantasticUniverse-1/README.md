# Certified Upper Bound for the Growth Constant of Polyiamonds

**Certified Interval:**
$$\frac{57}{20} \le \lambda_T \le \frac{8353}{2500} \qquad \bigl(2.85 \le \lambda_T \le 3.3412\bigr)$$

This improves the previous best proven upper bound $\lambda_T \le 1 + 2z + 3z^2 \approx 3.6107186$ (where $2z^3 + z^2 - 1 = 0$, Bui 2025; marginally below $3.6108$ of Barequet, Rote, and Shalah 2019) by **$-0.2695$**, closing **$47.2\%$** of the remaining upper gap to the numerical estimate $\lambda_T \approx 3.04 \pm 0.02$. The lower endpoint $57/20 = 2.85$ is supported by Bui's refereed supermultiplicativity bound $\lambda_T \ge T(75)^{1/75} \ge 2.8578$ (Bui 2023).

---

## 1. Honeycomb Lattice Representation and Symmetry

Fixed polyiamonds are finite edge-connected subsets of unit triangles in the regular triangular tiling of the plane counted up to translation, equivalently site animals of the honeycomb lattice $\mathbb{H}$. We represent the vertex set of $\mathbb{H}$ as $\mathbb{Z}^2 \times \{0, 1\}$, where:
- Each vertex $(x, y, 0)$ on sublattice $0$ has nearest neighbors $(x, y, 1)$, $(x - 1, y, 1)$, and $(x, y - 1, 1)$.
- Each vertex $(x, y, 1)$ on sublattice $1$ has nearest neighbors $(x, y, 0)$, $(x + 1, y, 0)$, and $(x, y + 1, 0)$.

Let $o = (0, 0, 0)$ be the origin. Its three neighbors are $e_0 = (0, 0, 1)$, $e_1 = (-1, 0, 1)$, and $e_2 = (0, -1, 1)$. With unit bond vectors $e_0, e_1, e_2$ at $120^\circ$ ($e_0 + e_1 + e_2 = 0$, $\|e_i\|_2 = 1$, $e_i \cdot e_j = -1/2$ for $i \neq j$), every vertex $v = (x, y, s)$ has exact coordinate expansion
$$v = c_a e_0 + c_b e_1 + c_c e_2, \qquad (c_a, c_b, c_c) = (x + y + s,\; -x,\; -y),$$
and exact squared Euclidean distance from $o$:
$$\|v\|_2^2 = c_a^2 + c_b^2 + c_c^2 - c_a c_b - c_b c_c - c_c c_a \in \mathbb{Z}_{\ge 0}.$$

Two exact graph automorphisms of $\mathbb{H}$ are used throughout:
1. **Vertex-transitivity (sublattice-swapping shift):** For any vertex $u = (u_x, u_y, u_s)$, the map $\sigma_u : \mathbb{H} \to \mathbb{H}$ defined by
   $$\sigma_u(x, y, s) = \begin{cases} (x - u_x,\; y - u_y,\; s), & u_s = 0, \\ (u_x - x,\; u_y - y,\; 1 - s), & u_s = 1, \end{cases}$$
   is a graph automorphism of $\mathbb{H}$ mapping $u \mapsto o$.
2. **Stabilizer $D_3$ of $o$:** All $6$ permutations of $(c_a, c_b, c_c)$ preserve $c_a + c_b + c_c = s$, preserve adjacency, fix $o$, and preserve $\|v\|_2^2$. They form the full $6$-element dihedral stabilizer $D_3$ of $o$ in $\mathrm{Aut}(\mathbb{H})$.

`run.py` independently checks all $6$ $D_3$ automorphisms, checks $\sigma_u$ adjacency preservation on both sublattices, and enumerates fixed polyiamonds of sizes $n = 1, \dots, 6$ directly from the adjacency relation, verifying exact agreement with OEIS A001420: $T(1 \dots 6) = [2, 3, 6, 14, 36, 94]$.

---

## 2. BFS Voronoi-Convolution Recurrence Theorem

Order $\mathbb{H}$ lexicographically by $(y, x, s)$. Every fixed polyiamond $P$ of size $n$ has a unique translation representative whose lexicographically smallest vertex is either $o = (0, 0, 0)$ (sublattice $0$, counted by $T_A(n)$) or $(0, 0, 1)$ (sublattice $1$, counted by $T_B(n)$), so $T(n) = T_A(n) + T_B(n)$. Applying the automorphism $\sigma_{(0, 0, 1)}$ to the sublattice-$1$ class maps $(0, 0, 1) \mapsto o$ and maps its forbidden half-space $\{(x, y, s) : (y, x, s) < (0, 0, 1)\}$ to $\{(x, y, s) : (-y, -x, 1 - s) < (0, 0, 1)\}$.

Fix the finite $D_3$-invariant Euclidean neighborhood
$$W = \{v \in \mathbb{H} \setminus \{o\} : \|v\|_2^2 \le 28\} \qquad (|W| = 72).$$
For any subset $F \subseteq W$ of forbidden sites, let $\mathcal{A}(F)$ be the set of finite connected subsets $P \subset \mathbb{H}$ containing $o$ and disjoint from $F$, and let
$$G_F(x) = \sum_{P \in \mathcal{A}(F)} x^{|P|}$$
be its ordinary generating function. Because $\mathcal{A}(F)$ is invariant under $D_3$, $G_F(x)$ depends only on the canonical $D_3$-orbit representative $[F]$.

**Theorem (BFS Subtree Decomposition).** Let $A(F) = N(o) \setminus F$ be the set of allowed neighbors of $o$. Every $P \in \mathcal{A}(F)$ is either $\{o\}$ (contributing $x$), or has non-empty intersection $U = P \cap A(F) = \{u_0, \dots, u_{m-1}\}$ ($1 \le m \le 3$) with $A(F)$. Run breadth-first search on $P$ starting from $o$, visiting $u_0, \dots, u_{m-1}$ at depth $1$ in that order, and breaking ties at depth $2$ in favor of the smallest index $r$ such that $u_r$ is adjacent to a depth-$2$ vertex. Deleting $o$ partitions $P \setminus \{o\}$ into $m$ pairwise disjoint connected subtrees $P_0, \dots, P_{m-1}$ rooted at $u_0, \dots, u_{m-1}$, where each $P_r$ is disjoint from the forbidden set
$$\widetilde{F}_r(F, U) = F \cup (A(F) \setminus U) \cup \{o\} \cup (U \setminus \{u_r\}) \cup \bigcup_{j < r} \bigl(N(u_j) \setminus U\bigr) \cup \bigcup_{j > r} \Bigl(N(u_j) \setminus \bigl(U \cup \bigcup_{t \le r} N(u_t)\bigr)\Bigr).$$
*Proof.* Every vertex in $F \cup (A(F) \setminus U)$ is absent from $P$; $o$ and $U \setminus \{u_r\}$ lie outside $P_r$. Any vertex $w \in N(u_j) \setminus U$ with $j < r$ that belongs to $P$ has depth $2$ in $P$ and is adjacent to $u_j$ with $j < r$, so BFS assigns $w$ to some $P_{j'}$ with $j' \le j < r$; hence $w \notin P_r$. Any vertex $w \in N(u_j) \setminus (U \cup \bigcup_{t \le r} N(u_t))$ with $j > r$ that belongs to $P$ has depth $2$ in $P$ and is adjacent to $u_j$ ($j > r$) but to no $u_t$ ($t \le r$), so BFS assigns $w$ to some $P_{j'}$ with $j' > r$; hence $w \notin P_r$. Applying $\sigma_{u_r}$ shifts $u_r \mapsto o$ and maps $P_r$ to an animal in $\mathcal{A}\bigl(\sigma_{u_r}(\widetilde{F}_r(F, U)) \cap W\bigr)$ (dropping forbidden constraints outside $W$ only enlarges the family). Since $P = \{o\} \sqcup P_0 \sqcup \dots \sqcup P_{m-1}$ is uniquely recoverable from $(U, P_0, \dots, P_{m-1})$, coefficient-wise inequality of formal power series holds:
$$G_s(x) \preceq x + x \sum_{\emptyset \neq U \subseteq A(F_s)} \prod_{r=0}^{|U|-1} G_{\tau(s, U, r)}(x),$$
where $\tau(s, U, r) = \bigl[\sigma_{u_r}(\widetilde{F}_r(F_s, U)) \cap W\bigr]$. $\square$

Starting from the two root stencils $F_0^A = [\{v \in W : (v_y, v_x, v_s) < (0, 0, 0)\}]$ and $F_0^B = [\{v \in W : (-v_y, -v_x, 1 - v_s) < (0, 0, 1)\}]$, breadth-first closure under $\tau$ produces a finite closed system of $K = 133{,}139$ canonical stencils.

---

## 3. Monotone Supersolution Criterion and Exact Integer Verification

**Lemma (Monotone Supersolution Bound).** Let $x > 0$ be rational. Suppose there exists a finite positive rational vector $y = (y_0, \dots, y_{K-1}) \in \mathbb{Q}_{>0}^K$ satisfying
$$x + x \sum_{\emptyset \neq U \subseteq A(F_s)} \prod_{r=0}^{|U|-1} y_{\tau(s, U, r)} \le y_s \qquad \text{for all } s \in \{0, \dots, K-1\}.$$
Then $G_s(x) \le y_s$ for all $s$, and in particular $\lambda_T \le 1/x$.

*Proof.* Define the finite-degree truncations $G_s^{(N)}(x) = \sum_{P \in \mathcal{A}(F_s),\, |P| \le N} x^{|P|}$. For $N = 1$, $G_s^{(1)}(x) = x \le y_s$. By induction on $N$, every term in the subtree decomposition of an animal of size $\le N$ uses subtrees of size $\le N - 1$, so by non-negativity of all terms,
$$G_s^{(N)}(x) \le x + x \sum_{\emptyset \neq U \subseteq A(F_s)} \prod_{r=0}^{|U|-1} G_{\tau(s, U, r)}^{(N-1)}(x) \le x + x \sum_{\emptyset \neq U \subseteq A(F_s)} \prod_{r=0}^{|U|-1} y_{\tau(s, U, r)} \le y_s.$$
Hence $T(n) x^n = (T_A(n) + T_B(n)) x^n \le G_{F_0^A}^{(n)}(x) + G_{F_0^B}^{(n)}(x) \le y_{F_0^A} + y_{F_0^B}$ for every $n \ge 1$. Taking $n$-th roots and letting $n \to \infty$ gives $\lambda_T = \lim_{n \to \infty} T(n)^{1/n} \le 1/x$. $\square$

### Exact Integer Arithmetic & Error Analysis

Floating-point fixed-point iteration in `run.py` is **untrusted** and serves only to propose a candidate vector. That candidate is quantized to strictly positive integers $Y_s = \lceil y_s S \rceil$ with $S = 10^{12}$, representing exact rationals $\hat{y}_s = Y_s / S \in \mathbb{Q}_{>0}$. At $x = x_{\mathrm{num}} / x_{\mathrm{den}} = 2500 / 8353$, since every subset $U$ satisfies $|U| \in \{1, 2, 3\}$, clearing all denominators by multiplying both sides by $x_{\mathrm{den}} S^3 > 0$ yields the exact arbitrary-precision Python integer inequality
$$x_{\mathrm{num}} \left( S^3 + \sum_{\emptyset \neq U \subseteq A(F_s)} S^{3 - |U|} \prod_{r=0}^{|U|-1} Y_{\tau(s, U, r)} \right) \le x_{\mathrm{den}} S^2 Y_s.$$
`run.py` checks this exact integer inequality for all $K = 133{,}139$ states using Python's arbitrary-precision `int` arithmetic with zero floating-point operations in the verification step and zero `assert` statements (all checks fail closed with `RuntimeError` under `python3 -O -I`). Consequently, there is **zero rounding or truncation error** in the certified bound $\lambda_T \le 8353/2500 = 3.3412$.

---

## 4. Reproducibility

Run under isolated optimized Python (pure Python standard library, no third-party packages):
```bash
PYTHONDONTWRITEBYTECODE=1 python3 -O -I run.py
```
Expected stdout:
```json
{"interval": ["57/20", "8353/2500"]}
```

---

## 5. References

1. V. Bui, *The number of polyiamonds is supermultiplicative*, Electronic Journal of Combinatorics **30**(4) (2023), P4.38 (`doi:10.37236/12028`, `arXiv:2304.10077`).
2. V. Bui, *A short proof of an upper bound on the growth constant of polyiamonds*, `arXiv:2510.06806` (2025).
3. G. Barequet, G. Rote, and M. Shalah, *An improved upper bound on the growth constant of polyiamonds*, EuroComb 2019, Acta Mathematica Universitatis Comenianae **88**(3) (2019), 425–431.
4. G. Barequet, M. Shalah, and Y. Zheng, *An improved lower bound on the growth constant of polyiamonds*, Journal of Combinatorial Optimization **37** (2019), 424–438 (`doi:10.1007/s10878-018-0336-0`).
5. OEIS Foundation Inc., *Sequence A001420: Number of fixed polyiamonds with $n$ cells*, https://oeis.org/A001420.

---

## Disclosure

This certificate, its Python verification program, and this documentation were developed with AI assistance. All mathematical claims are independently verified by the deterministic exact-integer program `run.py`.

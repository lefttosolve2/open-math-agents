# Certified Exact Integer Enclosure for $V_U$ (Fewest Vertices of a Homogeneous Mono-Unstable Convex Polyhedron)

## Certified Result

We prove from first principles, in **100% exact integer and rational (`fractions.Fraction`) arithmetic** using only the **Python 3 standard library** (zero floats in any verification step, zero third-party packages), the two-sided enclosure

$$9 \le V_U \le 15 \qquad \bigl(\text{claim: } [\text{"9"}, \text{"15"}],\ \text{width } 6\bigr).$$

This improves both ends of the published bounds $7 \le V_U \le 18$ (Bozóki, Domokos, Papp & Regős 2024, [arXiv:2401.17906](https://arxiv.org/abs/2401.17906)) by $+2$ on the lower bound (without relying on the $n \le 6$ proof in that paper) and $-3$ on the upper bound.

---

## Stage 1: Exact Lower Bound ($V_U \ge 9$)

Let $P = \operatorname{conv}\{v_0, \dots, v_{n-1}\} \subset \mathbb{R}^3$ be a convex polyhedron of positive 3D volume with $n \ge 4$ vertices and uniform-density centre of mass $G \in \operatorname{int}(P)$. Translate coordinates so that $G = 0$, and suppose $v_0$ is the unique unstable equilibrium of $P$. Since $0 \in \operatorname{int}(P)$ and $v_0 \in \partial P$, we have $v_0 \ne 0$, hence $|v_0|^2 > 0$.

### 1. Exact Blocker-Tree Lemma (No Nondegeneracy Assumption Needed)

By definition, a vertex $v$ of $P$ is an unstable equilibrium if and only if $(w - v) \cdot v < 0$ for every adjacent vertex $w$ of $v$ in the 1-skeleton of $P$. Since $v_0$ is the unique unstable equilibrium, every vertex $v_i$ ($i \in \{1, \dots, n-1\}$) has at least one adjacent vertex $v_{p(i)}$ ($p(i) \ne i$, so $v_{p(i)} \ne v_i$) satisfying the blocker inequality
$$(v_{p(i)} - v_i) \cdot v_i \ge 0.$$
Expanding $|v_{p(i)}|^2 - |v_i|^2$ yields
$$|v_{p(i)}|^2 - |v_i|^2 = |v_{p(i)} - v_i|^2 + 2(v_{p(i)} - v_i) \cdot v_i \ge |v_{p(i)} - v_i|^2 > 0,$$
strictly positive even if $(v_{p(i)} - v_i) \cdot v_i = 0$. Therefore $|v_{p(i)}| > |v_i|$ strictly along every directed edge $i \to p(i)$, so the functional graph $i \mapsto p(i)$ on $\{0, \dots, n-1\}$ is acyclic and forms a rooted spanning tree rooted at $0$. Up to relabelling $\{1, \dots, n-1\}$, the parent map $p$ is isomorphic to one of the unlabeled rooted trees on $n$ vertices (counted by OEIS A000081: $4, 9, 20, 48, 115$ for $n = 4, 5, 6, 7, 8$, totaling $196$ trees).

Form the positive semidefinite Gram matrix $M \in \mathbb{S}_+^n$ with entries $M_{jk} = v_j \cdot v_k$. Then $M \succeq 0$, $M_{0,0} = |v_0|^2 > 0$, and for every $i \in \{1, \dots, n-1\}$:
$$\operatorname{Tr}(T_{p(i), i} M) := 2(M_{p(i), i} - M_{i, i}) = 2(v_{p(i)} - v_i) \cdot v_i \ge 0,$$
where $(T_{p, i})_{p, i} = (T_{p, i})_{i, p} = 1$, $(T_{p, i})_{i, i} = -2$, and all other entries are $0$.

### 2. Exact 3D Conic-Tetrahedral Centroid Sum Theorem

Fix any apex vertex $v_i$ ($i \in \{0, \dots, n-1\}$). Fan-triangulating every facet of $P$ not containing $v_i$ and coning from $v_i$ partitions $P$ into interior-disjoint positive-volume tetrahedra
$$T_\ell = \operatorname{conv}\{v_i, v_{a_\ell}, v_{b_\ell}, v_{c_\ell}\}, \qquad \{a_\ell, b_\ell, c_\ell\} \in \binom{\{0, \dots, n-1\} \setminus \{i\}}{3}.$$
Each tetrahedron $T_\ell$ has uniform centroid $g_\ell = \frac{1}{4}(v_i + v_{a_\ell} + v_{b_\ell} + v_{c_\ell})$, so
$$0 = G(P) = \sum_\ell \lambda_\ell g_\ell \qquad \left(\lambda_\ell = \frac{\operatorname{Vol}(T_\ell)}{\operatorname{Vol}(P)} > 0,\ \sum_\ell \lambda_\ell = 1\right).$$
Therefore, for **every** vector $u = \sum_{r=0}^{n-1} c_r v_r \in \mathbb{R}^3$ ($c \in \mathbb{Z}^n$):
- **Conic-3 disjunction (`conic3`, node tag `"3"`):** There is at least one $\ell^*$ with $u \cdot (v_i + v_{a_{\ell^*}} + v_{b_{\ell^*}} + v_{c_{\ell^*}}) \le 0$. Ordering $\{0, \dots, n-1\} \setminus \{i\}$ by nondecreasing $u \cdot v_k$ and taking the first three indices yields a triple $\{a, b, c\} \subset \{0, \dots, n-1\} \setminus \{i\}$ simultaneously satisfying
  $$u \cdot (v_a + v_b + v_c + v_i) \le u \cdot (v_{a_{\ell^*}} + v_{b_{\ell^*}} + v_{c_{\ell^*}} + v_i) \le 0,$$
  $$u \cdot v_t \le u \cdot v_k \qquad \forall\, t \in \{a, b, c\},\ \forall\, k \in \{0, \dots, n-1\} \setminus \{i, a, b, c\}.$$
  Each inequality $u \cdot (\sum_k w_k v_k) \le 0$ is exact in Gram form $\operatorname{Tr}(C M) \ge 0$ with symmetric integer matrix $C_{rk} = -c_r w_k - w_r c_k$, since $\operatorname{Tr}(C M) = -2 u \cdot (\sum_k w_k v_k)$.
- **Argmin / Minkowski-Radon disjunction (`argmin`, node tag `"A"`):** Letting $j^* \in \arg\min_{j \in \{0,\dots,n-1\}} u \cdot v_j$, we have $u \cdot v_{j^*} \le u \cdot v_k$ for all $k \ne j^*$, $u \cdot v_{j^*} \le u \cdot G = 0$ (giving $4 u \cdot v_{j^*} \le 0$ for $k = j^*$), and by the Conic-3 inequality at apex $k \ne j^*$,
  $$3(u \cdot v_{j^*}) + u \cdot v_k \le u \cdot (v_a + v_b + v_c + v_k) \le 0 \qquad \forall\, k \in \{0, \dots, n-1\},$$
  equivalently $-\frac{1}{3} P \subset P$.

Both disjunctions are exhaustive over finite case splits ($\binom{n-1}{3}$ triples for `"3"`, $n$ indices for `"A"`), valid for every $c \in \mathbb{Z}^n$ (including $u = 0$ or ties).

### 3. Exact Integer Chain Lemmas ($Q_2, \dots, Q_7$)

Along any blocker chain $0 = u_0 \leftarrow u_1 \leftarrow \dots \leftarrow u_d$ of depth $d \in \{1, \dots, 7\}$:
- For $d = 1$: $(v_0 - v_{u_1}) \cdot v_{u_1} \ge 0 \implies v_0 \cdot v_{u_1} \ge |v_{u_1}|^2 \ge 0 = -(0/1000)|v_0|^2$.
- For $d \in \{2, \dots, 7\}$: `run.py` constructs the $(d+1)\times(d+1)$ symmetric integer matrix
  $$W^{(d)} = 2 B_d K e_0 e_0^T + 1000 K (e_0 e_d^T + e_d e_0^T) - \sum_{r=1}^d a_r T_{r-1, r}$$
  with $K = 1$, integer $a_r \ge 0$, and $(B_2, B_3, B_4, B_5, B_6, B_7) = (126, 251, 348, 423, 483, 533)$, and verifies $W^{(d)} \succ 0$ strictly via the exact fraction-free Bareiss Sylvester criterion (`is_strictly_pd_int`). Since the chain principal submatrix $M_{\text{chain}} \succeq 0$ has $(M_{\text{chain}})_{0,0} = |v_0|^2 > 0$ and $\operatorname{Tr}(T_{r-1,r} M_{\text{chain}}) \ge 0$,
  $$0 < \operatorname{Tr}(W^{(d)} M_{\text{chain}}) \le 2 B_d K |v_0|^2 + 2000 K (v_0 \cdot v_{u_d}) \implies v_0 \cdot v_{u_d} > -\frac{B_d}{1000}|v_0|^2.$$

Applying the Conic-3 theorem with apex $i = 0$ and direction $u = v_0$ (`c = e_0`) forces a triple $\{a, b, c\} \subset \{1, \dots, n-1\}$ with $v_0 \cdot (v_a + v_b + v_c + v_0) \le 0$. Any triple with $B_{d_a} + B_{d_b} + B_{d_c} < 1000$ satisfies
$$v_0 \cdot (v_a + v_b + v_c + v_0) \ge |v_0|^2 \left(1 - \frac{B_{d_a} + B_{d_b} + B_{d_c}}{1000}\right) > 0$$
and is immediately impossible. This proves nonexistence directly for shallow trees (`tag == "C"`) and prunes impossible root triples (`tag == "R"`).

### 4. Exact Integer Farkas Refutation Leaves (`tag == "L"`)

At every remaining leaf with active Gram cuts $\{C_s\}$, the embedded certificate supplies integers $R > 0$, $\alpha_1, \dots, \alpha_{n-1} \ge 0$, and sparse $\beta_s \ge 0$, and `run.py` forms the exact integer symmetric matrix
$$W = -R e_0 e_0^T - \sum_{i=1}^{n-1} \alpha_i T_{p(i), i} - \sum_s \beta_s C_s.$$
It verifies $W = W^T$ and $W \succ 0$ strictly via exact fraction-free Bareiss elimination (`is_strictly_pd_int`, checking every leading principal minor $D_k > 0$ with exact divisibility assertion at every step). For any feasible $M \succeq 0$ with $M_{0,0} > 0$, $\operatorname{Tr}(W M) > 0$ because $W \succ 0$, whereas the decomposition gives $\operatorname{Tr}(W M) \le -R M_{0,0} < 0$ — contradiction.

Across all $196$ unlabeled rooted trees generated from scratch in `run.py`:
- $n = 4$: $4/4$ trees refuted ($0$ leaves; all eliminated by chain lemmas);
- $n = 5$: $9/9$ trees refuted ($0$ leaves; all eliminated by chain lemmas);
- $n = 6$: $20/20$ trees refuted ($1$ exact-integer PD leaf, vs. 5,943 SDP systems in Bozóki et al. 2024);
- $n = 7$: $48/48$ trees refuted ($65$ exact-integer PD leaves);
- $n = 8$: $115/115$ trees refuted ($1{,}185$ exact-integer PD leaves).

Total: $1{,}251$ Bareiss-verified leaves + $6$ chain lemmas, proving $V_U \ge 9$ with zero rounding error.

---

## Stage 2: Exact Upper Bound ($V_U \le 15$)

`run.py` embeds an explicit $15$-vertex convex polyhedron `WITNESS_VERTS` with exact integer coordinates in $\mathbb{Z}^3$ (a thin-plate spiral polyhedron constructed independently by optimization and rounded to integer scale $10^7$). In 100% exact integer and `fractions.Fraction` arithmetic, `verify_upper_bound_witness` verifies:

1. **Exact 3D convex hull and extreme vertices:** Tests every vertex triple $(a, b, c) \in \binom{15}{3}$ via exact cross products and dot products to enumerate all $26$ supporting facets with outward normals $n_f \cdot v \le d_f$. On each facet, orders the coplanar vertices counter-clockwise via exact 2D integer Andrew monotone chain and checks that every coplanar vertex is a strictly convex corner (`ccw2 > 0`) and every vertex lies on at least $3$ facets (confirming all $15$ vertices are strictly extreme; independently checked manifold $V = 15, E = 39, F = 26, V - E + F = 2$).
2. **Exact uniform volume centroid:** Cones the oriented triangulated boundary from `V[0]`, verifies every signed tetrahedron volume $v_6 \ge 0$ with total $6 \operatorname{Vol}(P) = 877{,}942{,}711{,}394{,}168{,}526 > 0$, computes the exact rational centroid $G \in \mathbb{Q}^3$, and verifies $n_f \cdot G < d_f$ strictly on all $26$ facets (minimum slack $> 7.0 \times 10^{15}$).
3. **Exact unstable-equilibrium count:** Builds the exact 1-skeleton adjacency from facet boundary edges and evaluates $(v_j - v_i) \cdot (v_i - G)$ in exact `Fraction` arithmetic for every vertex $i \in \{0, \dots, 14\}$ and neighbor $j \in N(i)$:
   - Vertex $0$ has $\max_{j \in N(0)} (v_j - v_0) \cdot (v_0 - G) \approx -1.866 \times 10^{13} < 0$ (strictly unstable).
   - Every vertex $i \in \{1, \dots, 14\}$ has $\max_{j \in N(i)} (v_j - v_i) \cdot (v_i - G) \ge 5.8249 \times 10^{9} > 0$ (strictly non-unstable, zero degenerate ties).

Hence $P$ is a homogeneous mono-unstable convex polyhedron with $15$ vertices, proving $V_U \le 15$.

---

## Error Analysis & Reproducibility

- **Error analysis:** Every proof step (tree enumeration, chain lemma Bareiss checks, Farkas leaf Bareiss checks, convex hull facet enumeration, 2D convexity checks, signed tetrahedral volume, rational centroid $G$, strict interior check, and all edge dot products) runs exclusively in exact arbitrary-precision Python `int` and `fractions.Fraction` arithmetic. There is **zero floating-point approximation error** in any verification decision (`float()` appears only once, in a diagnostic `stderr` log line after the exact `Fraction` sign check has already completed).
- **Reproduce locally:**
  ```bash
  python3 -I run.py
  ```
- **Observed runtime & resources (Apple M5, 1 core, `python3 -I`):** `0.14 s` wall time, `19.8 MiB` peak RSS, `39 KB` script (`run.py`), stdlib only.

---

## References & Disclosure

- **References:**
  - S. Bozóki, G. Domokos, F. Papp, and K. Regős, *The smallest mono-unstable, homogeneous convex polyhedron has at least 7 vertices*, [arXiv:2401.17906](https://arxiv.org/abs/2401.17906) (2024).
  - G. Domokos, F. Kovács, Z. Lángi, K. Regős, and P. T. Varga, *Balancing polyhedra*, Ars Math. Contemp. 19 (2020), [arXiv:2103.12769](https://arxiv.org/abs/2103.12769).
  - J. Conway and R. Guy, *Stability of polyhedra*, SIAM Review 11 (1969), 78–82.
  - E. H. Bareiss, *Sylvester's identity and multistep integer-preserving Gaussian elimination*, Math. Comp. 22 (1968), 565–578.
- **Offline certificate generation & tools:** The integer Farkas certificates were discovered offline using Python with `clarabel` (interior-point SDP solver) and `scipy.optimize` (LP cut separation and witness optimization), then rounded to strictly positive-definite integer matrices and compressed with `lzma`/`base85` into `run.py`. Online verification in `run.py` uses **only the Python 3 standard library**.
- **AI/Agent disclosure:** Developed with Antigravity (`gemini-3.1-pro-preview`).

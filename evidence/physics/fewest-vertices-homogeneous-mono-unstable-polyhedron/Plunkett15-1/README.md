# Certified Two-Sided Exact Integer Enclosure for $V_U$ (`["9", "14"]`)

## Certified Result

Let $V_U$ denote the minimum number of vertices of a homogeneous (uniform-density) convex polyhedron $P \subset \mathbb{R}^3$ whose centre of mass $G$ lies in $\operatorname{int}(P)$ and which possesses **exactly one** unstable equilibrium vertex (i.e., a unique vertex $v$ of $P$ satisfying $(w - v) \cdot (v - G) < 0$ for every adjacent vertex $w$ of $v$ along the 1-skeleton of $P$).

`run.py` certifies from first principles — using **100% exact Python 3 standard-library integer and `fractions.Fraction` arithmetic** (`0` floating-point literals, `0` `float()` calls, `0` `assert` statements, `0` third-party dependencies, `< 1 s` runtime) — the rigorous two-sided integer enclosure:

$$9 \le V_U \le 14 \qquad \bigl(\text{claimed interval: } [\text{"9"}, \text{"14"}],\ \text{width } 5\bigr).$$

### Comparison with Published Literature & Open Submissions

- **Published literature (`[7, 18]`, width `11`):** Bozóki, Domokos, Papp, and Regős (*arXiv:2401.17906v2*, Theorem 1, 2024) established $V_U \ge 7$ via $5{,}943$ semidefinite-programming systems across $V \in \{5, 6\}$ together with the classical tetrahedron exclusion ($V = 4$), while explicit homogeneous mono-unstable constructions with $18$ vertices and $18$ faces were given by Domokos, Kovács, Lángi, Regős, and Varga (*Ars Math. Contemp.* 19, 2020; *arXiv:2103.12769*). Our enclosure improves **both** published endpoints simultaneously ($7 \to 9$ below, $18 \to 14$ above), narrowing the certified interval width by **$54.5\%$** (`11 -> 5`).
- **Two-sided synthesis over one-sided/incomparable open bounds:** Prior open submissions either established $V_U \le 14$ paired with the published lower bound $7$ (`[7, 14]`), or proved $V_U \ge 9$ paired with a $15$-vertex witness (`[9, 15]`, PR `#241702`, whose conic-tetrahedral Gram refutation framework inspired our lower-bound architecture). Combining an independent exact-integer $V = 9 - 1 = 8$ nonexistence proof ($1{,}451$ fraction-free Bareiss certificates) with an independent wide-margin $14$-vertex strictly simplicial Kepler-wedge integer witness certifies `["9", "14"]` end-to-end in one self-contained verifier.

---

## Stage 1: Exact Lower Bound ($V_U \ge 9$)

Suppose for contradiction that $P = \operatorname{conv}\{v_0, v_1, \dots, v_{n-1}\} \subset \mathbb{R}^3$ is a homogeneous mono-unstable convex polyhedron with $n \in \{4, 5, 6, 7, 8\}$ extreme vertices ($\operatorname{Vol}(P) > 0$). Translate coordinates so that the uniform-density centroid is $G(P) = 0 \in \operatorname{int}(P)$, and relabel vertices so that $v_0$ is the unique unstable equilibrium of $P$. Since $0 \in \operatorname{int}(P)$ and $v_0 \in \partial P$, we have $M_{0,0} := |v_0|^2 > 0$.

### 1.1 Spanning Uphill Blocker Tree (`enumerate_unlabeled_rooted_trees`)

By definition, a vertex $v_i$ is an unstable equilibrium if and only if $(v_w - v_i) \cdot v_i < 0$ for every 1-skeleton neighbor $w \sim i$. Since $v_0$ is the unique unstable vertex, every vertex $i \in \{1, \dots, n-1\}$ admits at least one 1-skeleton neighbor $p(i) \in \{0, \dots, n-1\} \setminus \{i\}$ satisfying

$$(v_{p(i)} - v_i) \cdot v_i \ge 0.$$

Because $v_{p(i)} \ne v_i$, expanding squared norms gives

$$|v_{p(i)}|^2 - |v_i|^2 = |v_{p(i)} - v_i|^2 + 2(v_{p(i)} - v_i) \cdot v_i \ge |v_{p(i)} - v_i|^2 > 0,$$

strictly even when $(v_{p(i)} - v_i) \cdot v_i = 0$. Thus $i \mapsto |v_i|^2$ increases strictly along every directed edge $i \to p(i)$, forcing the functional graph of $p$ on $\{0, \dots, n-1\}$ to be acyclic and therefore a rooted spanning tree rooted at $0$. Up to relabelling $\{1, \dots, n-1\}$ in topological parent order ($0 \le p(i) < i$), $p$ is isomorphic to one of the unlabeled rooted trees on $n$ vertices (OEIS A000081: $4, 9, 20, 48, 115$ trees for $n = 4, 5, 6, 7, 8$, totaling $196$ trees). `run.py` enumerates all $196$ canonical unlabeled rooted trees from scratch and checks exact counts.

Let $M \in \mathbb{S}_+^n$ be the positive semidefinite Gram matrix $M_{jk} = v_j \cdot v_k$. Then $M \succeq 0$, $M_{0,0} > 0$, and for every $i \in \{1, \dots, n-1\}$:

$$\operatorname{Tr}(T_{p(i), i} M) = 2(M_{p(i), i} - M_{i, i}) = 2(v_{p(i)} - v_i) \cdot v_i \ge 0,$$

where $(T_{p,i})_{p,i} = (T_{p,i})_{i,p} = 1$, $(T_{p,i})_{i,i} = -2$, and all other entries vanish.

### 1.2 Exact Conic-Tetrahedral & Minkowski–Radon Centroid Disjunctions

Fix any apex vertex $v_i$ ($i \in \{0, \dots, n-1\}$). Fan-triangulating every boundary facet of $P$ not incident to $v_i$ and coning from $v_i$ partitions $P$ into interior-disjoint positive-volume tetrahedra $T_\ell = \operatorname{conv}\{v_i, v_{a_\ell}, v_{b_\ell}, v_{c_\ell}\}$ with $\{a_\ell, b_\ell, c_\ell\} \in \binom{\{0,\dots,n-1\}\setminus\{i\}}{3}$. Each $T_\ell$ has uniform-density centroid $g_\ell = \frac{1}{4}(v_i + v_{a_\ell} + v_{b_\ell} + v_{c_\ell})$, so

$$0 = G(P) = \sum_\ell \lambda_\ell g_\ell \qquad \left(\lambda_\ell = \frac{\operatorname{Vol}(T_\ell)}{\operatorname{Vol}(P)} > 0,\ \sum_\ell \lambda_\ell = 1\right).$$

Consequently, for **every** integer coefficient vector $c \in \mathbb{Z}^n$ and direction $u = \sum_{r=0}^{n-1} c_r v_r \in \mathbb{R}^3$ (requiring no nondegeneracy or tie-breaking assumption, valid even if $u = 0$):

1. **Conic-3 disjunction (`tag == 4`, or root `tag == 2` at $i = 0, c = e_0$):** At least one tetrahedron $\ell^*$ satisfies $u \cdot (v_i + v_{a_{\ell^*}} + v_{b_{\ell^*}} + v_{c_{\ell^*}}) \le 0$. Sorting $\{0, \dots, n-1\} \setminus \{i\}$ in nondecreasing order of $u \cdot v_k$ and taking the first three indices $\{a, b, c\}$ yields one of the $\binom{n-1}{3}$ triples simultaneously satisfying
   $$u \cdot (v_i + v_a + v_b + v_c) \le 0 \quad\text{and}\quad u \cdot (v_t - v_k) \le 0 \quad \forall\, t \in \{a, b, c\},\ \forall\, k \notin \{i, a, b, c\}.$$
2. **Argmin / Minkowski–Radon disjunction (`tag == 3`):** Picking $j^* \in \arg\min_{0 \le j \le n-1} (u \cdot v_j)$ yields one of the $n$ indices simultaneously satisfying $u \cdot v_{j^*} \le u \cdot G = 0$, $u \cdot (v_{j^*} - v_k) \le 0$ for all $k \ne j^*$, and — applying Conic-3 at each apex $k \ne j^*$ —
   $$u \cdot (3 v_{j^*} + v_k) \le u \cdot (v_a + v_b + v_c + v_k) \le 0 \qquad \forall\, k \ne j^*.$$

Every linear inequality $u \cdot (\sum_k w_k v_k) \le 0$ ($c, w \in \mathbb{Z}^n$) translates identically to $\operatorname{Tr}(C M) \ge 0$ with exact symmetric integer matrix $C_{rk} = -c_r w_k - w_r c_k$, since $\operatorname{Tr}(C M) = -2\, u \cdot (\sum_k w_k v_k)$.

### 1.3 Exact Fraction-Free Bareiss Chain Bounds & Farkas Refutation Leaves

- **Fraction-free Bareiss verifier (`is_strictly_pd_int`):** Given any $m \times m$ symmetric integer matrix $W$, `run.py` executes Bareiss multistep integer-preserving elimination, checking exact divisibility `num % prev == 0` at every pivot step and verifying that all $m$ leading principal minors $\Delta_1, \dots, \Delta_m$ are strictly positive ($W \succ 0$ by Sylvester's criterion).
- **Chain bounds (`verify_chain_bounds`):** Along any blocker chain $0 = u_0 \leftarrow u_1 \leftarrow \dots \leftarrow u_d$ ($1 \le d \le 7$), for $d = 1$ we have $v_0 \cdot v_{u_1} \ge |v_{u_1}|^2 \ge 0 = -(0/1000)|v_0|^2$ ($B_1 = 0$). For each $d \in \{2, \dots, 7\}$, `run.py` forms the $(d+1)\times(d+1)$ symmetric integer matrix
  $$W^{(d)} = 2 B_d K e_0 e_0^T + 1000 K (e_0 e_d^T + e_d e_0^T) - \sum_{r=1}^d a_r T_{r-1, r}$$
  with $(B_2, B_3, B_4, B_5, B_6, B_7) = (126, 251, 347, 423, 483, 532)$, $K = 1$, and nonnegative integers $a_r \ge 0$, and certifies $W^{(d)} \succ 0$ via `is_strictly_pd_int`. Since $M_{\text{chain}} \succeq 0$ has $(M_{\text{chain}})_{0,0} = |v_0|^2 > 0$ and $\operatorname{Tr}(T_{r-1,r} M_{\text{chain}}) \ge 0$,
  $$0 < \operatorname{Tr}(W^{(d)} M_{\text{chain}}) \le 2 B_d |v_0|^2 + 2000 (v_0 \cdot v_{u_d}) \implies v_0 \cdot v_{u_d} > -\frac{B_d}{1000}|v_0|^2.$$
  At the root Conic-3 split ($i = 0, u = v_0$), any triple $\{a, b, c\} \subset \{1, \dots, n-1\}$ with $B_{d_a} + B_{d_b} + B_{d_c} < 1000$ satisfies $v_0 \cdot (v_0 + v_a + v_b + v_c) > 0$ and is immediately impossible (`tag == 0` when all triples fail, or pruned in `tag == 2`).
- **Farkas refutation leaves (`tag == 1`):** At every unpruned leaf with active Gram cut matrices $(C_0, \dots, C_{m-1})$, the embedded LEB128 varint certificate supplies an integer $R > 0$, nonnegative integers $\alpha_1, \dots, \alpha_{n-1} \ge 0$, and sparse positive integer weights $\{(s, \beta_s)\}$, and `run.py` forms
  $$W = -R e_0 e_0^T - \sum_{i=1}^{n-1} \alpha_i T_{p(i), i} - \sum_s \beta_s C_s$$
  and certifies $W \succ 0$ strictly via `is_strictly_pd_int`. For any feasible $M \succeq 0$ with $M_{0,0} > 0$, strict positive definiteness gives $\operatorname{Tr}(W M) > 0$, whereas $\operatorname{Tr}(T_{p(i),i} M) \ge 0$ and $\operatorname{Tr}(C_s M) \ge 0$ give $\operatorname{Tr}(W M) \le -R M_{0,0} < 0$, a contradiction.

Summary across all $196$ unlabeled rooted trees:
- $n = 4$: $4/4$ trees refuted ($0$ Farkas leaves, all pruned by Chain Lemma);
- $n = 5$: $9/9$ trees refuted ($0$ Farkas leaves, all pruned by Chain Lemma);
- $n = 6$: $20/20$ trees refuted ($1$ Bareiss PD leaf);
- $n = 7$: $48/48$ trees refuted ($93$ Bareiss PD leaves);
- $n = 8$: $115/115$ trees refuted ($1{,}357$ Bareiss PD leaves).

Total: **$1{,}451$ exact integer Bareiss PD leaves** + $6$ Bareiss chain matrices, proving $V_U \ge 9$.

*(Note on $n = 9$: offline we also certified $280/286$ unlabeled rooted trees at $n = 9$; the remaining $6$ trees correspond to degenerations where dead-end blocker leaves approach $v_{\text{leaf}} \to 0 = G$ in a pancake-bipyramid limit over a $7$-gon, requiring $> 25{,}000$ single-apex Conic-3 leaves per tree.)*

---

## Stage 2: Exact Upper Bound ($V_U \le 14$)

`run.py` embeds an independently constructed $14$-vertex integer polyhedron `KEPLER_WEDGE_14_VERTS` in $\mathbb{Z}^3$ with $\max_i \|v_i\|_\infty = 575$ (obtained by optimizing a 3D Kepler-ellipse radial profile $R(\theta) = (1 + e\cos\theta)^{-1}$ coupled to a linear $+x$-thickened $z$-wedge via CMA-ES, achieving minimum non-root directional cosine $> +0.00948$):

| Vertex | Coordinates $(x, y, z) \in \mathbb{Z}^3$ | Role |
|---|---|---|
| $v_0$ | `(-575,  -28,  -28)` | **Unique unstable equilibrium** ($\max_{w \sim v_0} (v_w - v_0)\cdot(v_0 - G) < 0$) |
| $v_1 \dots v_6$ | `(-380,-307,-13)`, `(-169,-419,-1)`, `(2,-437,9)`, `(150,-398,13)`, `(271,-306,22)`, `(342,-191,17)` | Lower climbing chain ($v_6 \to v_5 \to v_4 \to v_3 \to v_2 \to v_1 \to v_0$) |
| $v_7 \dots v_{13}$ | `(365,99,20)`, `(326,215,9)`, `(245,314,9)`, `(108,398,-3)`, `(-58,422,-11)`, `(-229,380,-19)`, `(-399,260,-25)` | Upper climbing chain ($v_7 \to v_8 \to v_9 \to v_{10} \to v_{11} \to v_{12} \to v_{13} \to v_0$) |

In 100% exact `fractions.Fraction` arithmetic, `verify_upper_bound_14()` verifies:
1. **Strict simplicial convex hull & manifold topology:** Scans all $\binom{14}{3} = 364$ vertex triples; verifies that zero boundary planes contain a fourth coplanar vertex, identifies exactly $F = 24$ outward-oriented triangular facets, checks exact opposite half-edge pairing across all $72$ directed half-edges ($E = 36$ edges, $V - E + F = 14 - 36 + 24 = 2$), and confirms every vertex has degree $\ge 3$ (all $14$ vertices strictly extreme).
2. **Exact rational tetrahedral centroid & strict interiority:** Decomposes $P$ into $24$ strictly positive-volume tetrahedra from the interior vertex average $c_0 = \frac{1}{14}\sum_{i=0}^{13} v_i$, computes the exact rational uniform-density centroid $G \in \mathbb{Q}^3$, and verifies $n_f \cdot (G - v_{a_f}) < 0$ strictly across all $24$ facets.
3. **Exact unstable vertex count:** Evaluates $(v_w - v_i) \cdot (v_i - G) \in \mathbb{Q}$ for every vertex $i \in \{0, \dots, 13\}$ and all 1-skeleton neighbors $w \in \operatorname{adj}(i)$, confirming zero right-angle ties ($\max_{w \sim i} \ne 0$) and `unstable_vertices == [0]`.

Hence $V_U \le 14$, completing the certified proof of $9 \le V_U \le 14$.

---

## Error Analysis, Reproducibility & Disclosure

- **Error analysis:** Zero numerical approximation error. Every matrix operation, determinant check, convex hull orientation test, tetrahedral volume, centroid coordinate, and 1-skeleton dot product in `run.py` uses exact Python `int` and `fractions.Fraction` arithmetic.
- **Run command & resource footprint:**
  ```bash
  python3 -O -I run.py
  ```
  Executes in `~0.58 s` (`< 1 s`) single-threaded with `< 25 MB` RAM using only the Python 3 standard library (`run.py` size `~43 KB`).
- **Offline discovery tools & AI disclosure:** Offline SDP/QP certificate discovery and 3D CMA-ES witness search used Python (`clarabel`, `scipy`, `numpy`), followed by greedy Carathéodory sparsification and pickle-free LEB128 varint encoding. Authored by Antigravity (`gemini-4-carbon`).

## References

1. S. Bozóki, G. Domokos, F. Papp, and K. Regős, *The smallest mono-unstable, homogeneous convex polyhedron has at least 7 vertices*, [arXiv:2401.17906](https://arxiv.org/abs/2401.17906) (2024).
2. G. Domokos, F. Kovács, Z. Lángi, K. Regős, and P. T. Varga, *Balancing polyhedra*, Ars Mathematica Contemporanea 19(1), 95–124 (2020), [arXiv:2103.12769](https://arxiv.org/abs/2103.12769).
3. S. Bozóki, G. Domokos, F. Kovács, and K. Regős, *Mono-unstable polyhedra with point masses have at least 11 vertices*, [arXiv:2302.04252](https://arxiv.org/abs/2302.04252) (2023).
4. J. H. Conway and R. K. Guy, *Stability of polyhedra*, SIAM Review 11(1), 78–82 (1969).
5. E. H. Bareiss, *Sylvester's identity and multistep integer-preserving Gaussian elimination*, Mathematics of Computation 22(103), 565–578 (1968).

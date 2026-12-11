# Certified Two-Sided Enclosure for the Residual Entropy of Diamond-Lattice Ice (Cubic Ice Ic)

## Claimed Enclosure

We certify that the residual entropy configuration constant of the ice model (Eulerian orientations) on the 3D diamond lattice,
$$w = \lim_{n \to \infty} E(D_n)^{1/N_n},$$
satisfies the rigorous two-sided bound
$$w \in [1.5068047,\; 1.51083],$$
with `run.py` outputting `{"interval": ["1.506804731", "1.510825295"]}` in ~129 s on 1 core and ~871 MiB peak RSS (`0.85 GiB`). Both endpoints are proved completely from first principles inside `run.py` with zero external unrefereed bounds, advancing the problem's stated progress thresholds ($a > 1.5053744189$ and $b < 1.52769873835$) on both sides.

---

## 1. Proof of the Lower Bound ($w \ge 1.506804731$)

### 1.1 Exact Positive Even-Subgraph Expansion and Marked-Pairing Polymer Gas

Let $G = D_n$ be the periodic diamond lattice on $N = 2 n^3$ vertices ($n^3$ A-sites and $n^3$ B-sites, $2N$ edges). Assign an edge spin $\sigma_e \in \{+1, -1\}$ to each edge $e$ oriented from its A-endpoint to its B-endpoint. A configuration is a valid 2-in/2-out ice state iff $\sum_{e \ni v} \sigma_e = 0$ at every vertex $v \in V(G)$. Expanding the local indicator function on $\{\pm 1\}^4$ in the Walsh–Hadamard basis gives the exact identity
$$\mathbf{1}\!\left[\sum_{i=1}^4 \sigma_i = 0\right] = \frac{3}{8}\left(1 - \frac{1}{3}\sum_{1 \le i < j \le 4} \sigma_i \sigma_j + \sigma_1 \sigma_2 \sigma_3 \sigma_4\right).$$
Multiplying over all $N$ vertices and summing over all $2^{2N}$ edge-spin assignments leaves only subgraphs $F \subseteq E(G)$ in which every vertex has even degree $\deg_F(v) \in \{0, 2, 4\}$. Because $G$ is bipartite, $\sum_{v \in A} \deg_F(v) = \sum_{v \in B} \deg_F(v) = |E(F)|$ implies $2 n_2^A(F) \equiv 2 n_2^B(F) \pmod 4$, so the total number of degree-2 vertices $n_2(F) = n_2^A(F) + n_2^B(F)$ is always even, and $(-1/3)^{n_2(F)} = 3^{-n_2(F)} > 0$. Since $2^{2N} (3/8)^N = (3/2)^N$, we obtain the exact positive expansion:
$$E(D_n) = \left(\frac{3}{2}\right)^N Z_{\mathrm{even}}(D_n), \qquad Z_{\mathrm{even}}(D_n) := \sum_{F \subseteq E(D_n)\text{ even}} 3^{-n_2(F)}.$$

Now note that $2 n_2(F) + 4 n_4(F) = 2 |E(F)| \implies n_2(F) = |E(F)| - 2 n_4(F)$, so $3^{-n_2(F)} = 3^{-|E(F)|} \cdot 9^{n_4(F)}$. At every degree-4 vertex $v \in V_4(F)$, split the factor $9 = 1 + 1 + 1 + 6$ into four states:
- **3 unmarked pairing states** (weight $1$ each), corresponding to the three ways to pair the four incident edges at $v$ into two independent degree-2 passages;
- **1 marked state** (weight $6$), in which all four incident edges at $v$ are glued together into a single degree-4 marked vertex.

Expanding $\prod_{v \in V_4(F)} (1 + 1 + 1 + 6)$ decomposes every choice uniquely into pairwise edge-disjoint connected components (**marked polymers**) $\gamma_1, \dots, \gamma_r$, where each polymer $\gamma$ is uniquely specified by its edge set $E(\gamma)$, its subset of marked degree-4 vertices $M(\gamma) \subseteq V_4(\gamma)$, and its unmarked pairing at every $w \in V_4(\gamma) \setminus M(\gamma)$, carrying exact weight
$$z(\gamma) = 6^{|M(\gamma)|} \cdot 3^{-|E(\gamma)|}.$$
Hence $Z_{\mathrm{even}}(D_n) = Z_{\mathrm{HC}}(\mathcal{M}_{\mathrm{all}})$, the exact hard-core partition function of edge-disjoint polymers. Dropping any subset of polymers preserves positivity, so $Z_{\mathrm{even}}(D_n) \ge Z_{\mathrm{HC}}(\mathcal{M})$ for any finite translation- and symmetry-invariant collection $\mathcal{M}$ of pairwise-distinct connected marked polymers (for $n$ larger than the maximum polymer diameter, all polymers embed identically in $D_n$ as in the infinite diamond lattice).

### 1.2 Pairwise-Disjoint Polymer Families Enumerated Exactly in `run.py`

We stratify $\mathcal{M}$ strictly by the number of marked vertices $|M(\gamma)|$ and the topology of the 4-regular multigraph obtained by deleting $M(\gamma)$ (contracting the open unmarked Eulerian walks between marked vertices):

1. **$|M| = 0$ (unmarked Eulerian circuits, $L \le 28$):** Connected components with zero marked vertices are undirected closed edge-simple trails with chosen pairings at any self-intersection, weight $3^{-L}$. `mitm_trails_rooted` computes exact integer counts of rooted directed trails starting at $e_0 = (A(0,0,0), 0)$ via meet-in-the-middle using 3-fold symmetry on step 2 and exact $y \leftrightarrow z$ reflection symmetry on the midpoint; per-vertex count is $\frac{2}{L} \cdot \text{rooted}(L)$.
2. **$|M| = 1$ (1-mark polymers):** Deleting the unique marked vertex $v$ leaves two edge-disjoint open Eulerian walks ending at $v$, which close uniquely at $v$ into an unordered pair $\{T_1, T_2\}$ of edge-disjoint Eulerian circuits using complementary edge-pairs at $v$ (neither visiting $v$ twice). Thus $|M| = 1$ polymers are in exact 1-to-1 bijection with tuples $(v, \{T_1, T_2\})$, each carrying weight $6 \cdot 3^{-(L_1 + L_2)}$. `run.py` counts all pairs with $L_1, L_2 \le 16$ directly via `uint64` bitsets, plus $(6, 18\dots 26)$, $(8, 18\dots 24)$, $(10, 18\dots 22)$, and $(12, 18\dots 20)$ via MITM reduced by the exact 4-element stabilizer of split $(0,1)|(2,3)$ at $A(0,0,0)$ generated by $(x,y,z) \mapsto (x,z,y)$ and the lattice involution $(x,y,z) \mapsto (-x-y-z, y, z)$.
3. **$|M| = 2$, Type 2A (3-chains $T_1 - u - T_2 - v - T_3$, $L \le 30$):** Multigraph topology on $\{u, v\}$ has one self-loop at $u$ ($T_1$), two parallel arcs between $u$ and $v$ ($T_2$), and one self-loop at $v$ ($T_3$). Because $T_1, T_2, T_3$ are pairwise edge-disjoint and saturate all 4 edges at $u$ and $v$, $T_1$ cannot visit $v$ and $T_3$ cannot visit $u$, so every such triple defines a unique Type 2A polymer of weight $36 \cdot 3^{-L}$. Fixing $u = A(0,0,0)$ and $T_2$ on $(2,3)$ covers 1 of 6 ordered choices of (pair for $T_2$, complementary pair for $T_1$) and counts each unordered $\{u, v\}$ twice ($6 / 2 = 3$).
4. **$|M| = 2$, Type 2B (4-bananas $u \equiv\equiv v$, $L \le 28$):** Multigraph topology on $\{u, v\}$ has four parallel arcs between $u$ and $v$ (zero self-loops, strictly disjoint from Type 2A). Built from edge-disjoint simple polygon pairs $(C_1, C_2)$ ($L_1, L_2 \le 14$) sharing $u_0 = A(0,0,0)$ and a second vertex $v_o \ne u_0$, deduplicated strictly by `(E(C_1) | E(C_2), v_o)` across all three splits so each unordered $\{u_0, v_o\}$ is counted at most twice (weight $36/2 = 18 \cdot 3^{-L}$).
5. **$|M| = 3$, Type 3A (4-chains $C_1 - u - C_2 - v - C_3 - w - C_4$, $L \le 28$):** Multigraph on $\{u, v, w\}$ has a unique loop-free middle vertex $v$ with double edges to $u$ and $w$, and self-loops at $u, w$. Fixing $v = A(0,0,0)$ on split $(0,1)|(2,3)$ counts each chain once per split (3 splits, weight $6^3 = 216 \cdot 3^{-L}$).
6. **$|M| = 3$, Type 3B (3-stars, $L \le 28$):** Multigraph on $\{v_1, v_2, v_3\}$ is a triangle (central cycle $C_0$) with one self-loop at each of $v_1, v_2, v_3$ (strictly disjoint topology from Type 3A). Fixing $v_1 = A(0,0,0)$ with $C_0$ on $(0,1)$ covers 1 of 6 pairs and counts each unordered $\{v_1, v_2, v_3\}$ three times ($6/3 = 2$, weight $216 \cdot 3^{-L}$).

### 1.3 Edge-Removal Telescoping Pressure Bound and Strict-Convexity Quadrature

Scale all polymer activities by $t \in [0, 1]$ and integrate the exact identity
$$\frac{1}{N} \log Z_{\mathrm{HC}}(\mathcal{M}) = \int_0^1 \frac{1}{N} \sum_{\gamma \in \mathcal{M}} z(\gamma) \, \frac{Z_{\mathrm{HC}}(G \setminus E(\gamma); t)}{Z_{\mathrm{HC}}(G; t)} \, dt.$$
For any connected polymer $\gamma$ of $L$ edges, order its edges $e_1, e_2, \dots, e_L$ so that every $e_j$ ($j \ge 2$) is adjacent to at least one previously removed edge $p(e_j) \in \{e_1, \dots, e_{j-1}\}$, and set $G_j := G \setminus \{e_1, \dots, e_{j-1}\}$. Telescoping gives
$$\frac{Z_{\mathrm{HC}}(G \setminus E(\gamma); t)}{Z_{\mathrm{HC}}(G; t)} = \prod_{j=1}^L \frac{Z_{\mathrm{HC}}(G_j \setminus \{e_j\}; t)}{Z_{\mathrm{HC}}(G_j; t)}.$$
Every valid independent set in $G_j$ either avoids $e_j$ (total weight $Z_{\mathrm{HC}}(G_j \setminus \{e_j\}; t)$) or contains a unique polymer $\eta \subseteq G_j$ covering $e_j$ together with an independent set in $G_j \setminus E(\eta) \subseteq G_j \setminus \{e_j\}$ (total weight $\le t z(\eta) Z_{\mathrm{HC}}(G_j \setminus \{e_j\}; t)$). Therefore
$$\frac{Z_{\mathrm{HC}}(G_j \setminus \{e_j\}; t)}{Z_{\mathrm{HC}}(G_j; t)} \ge \frac{1}{1 + t \sum_{\eta \subseteq G_j,\; e_j \in \eta} z(\eta)}.$$

Let $W_e := \sum_{\eta \ni e_0} z(\eta) = \sum_L \frac{L}{2} z_L$ (by edge-transitivity of diamond, 2 edges/vertex) and $W_{\mathrm{adj}} := \sum_{\eta \supseteq \{e_a, e_b\}} z(\eta)$ (by transitivity on all $6N$ unordered pairs of adjacent edges). An Eulerian polymer of length $L$ with $n_4$ degree-4 vertices contains $n_2 \binom{2}{2} + n_4 \binom{4}{2} = L + 4 n_4$ adjacent edge-pairs, so $W_{\mathrm{adj}} \ge \frac{1}{6} \sum_\gamma (L(\gamma) + 4 |M(\gamma)|) z(\gamma)$.
- At $j = 1$: the sum is $\le W_e$.
- Whenever $e_j$ has one previously deleted neighbor $p(e_j)$: all $\eta \supseteq \{e_j, p(e_j)\}$ are already absent from $G_j$, so the sum is $\le W_e - W_{\mathrm{adj}}$.
- Whenever $e_j$ is the closing edge of a circuit (joining two distinct previously deleted edges $e_a, e_b$ at opposite endpoints of $e_j$, forming a gauche or trans 3-path): all $\eta$ containing $\{e_j, e_a\}$ or $\{e_j, e_b\}$ are absent from $G_j$. Their total weight equals $W_{\mathrm{adj}} + W(\eta \supseteq \{e_j, e_b\},\; e_a \notin \eta) \ge W_{\mathrm{adj}} + \mathrm{extra}$, where $\mathrm{extra}_g$ (gauche) and $\mathrm{extra}_t$ (trans) are lower-bounded by summing $3^{-L}$ over the strict subset of unmarked trails $T \in \mathcal{M}_0$ ($L \le 16$) passing once through $A(0,0,0)$ on pair $(0,1)$ and avoiding the gauche or trans third edge at $B(0,0,0)$. Every 3-path of a chair hexagon $C_6$ is gauche (using $\mathrm{extra}_g$); every closing edge of a general trail, 1-mark pair (2 circuits $\implies 2$ closing edges), Type 2A 3-chain (3 closing edges), or Type 3A/3B polymer (4 closing edges) uses $\mathrm{extra}_{\mathrm{any}} := \min(\mathrm{extra}_g, \mathrm{extra}_t)$.

All polymer weights, $W_e$, $W_{\mathrm{adj}}$, $\mathrm{extra}_g$, and $\mathrm{extra}_{\mathrm{any}}$ are evaluated in exact `fractions.Fraction` arithmetic. Every integrand $g(t) = (1 + a_0 t)^{-1} (1 + a_1 t)^{-m} (1 + a_2 t)^{-k}$ with $a_i > 0$ has $\phi(t) = \ln g(t)$ satisfying $\phi''(t) > 0$, hence $g''(t) = g(t)(\phi''(t) + \phi'(t)^2) > 0$ (strictly convex on $[0, 1]$). By Jensen's inequality on each of the $N_{\mathrm{quad}} = 200$ equal subintervals, the midpoint Riemann sum is a rigorous lower bound on $\int_0^1 g(t)\,dt$. Evaluating it in 50-digit outward-rounded `mpmath.iv` interval arithmetic gives $w \ge \frac{3}{2} e^{p_{\mathrm{lo}}} \ge 1.506804731$.

---

## 2. Proof of the Upper Bound ($w \le 1.510825295$)

### 2.1 Self-Contained 2-Lift Inequality ($E(\widetilde{G}) \le E(G)^2$)

For any finite 4-regular graph $G = (V, E)$, orient each edge arbitrarily and write the local 2-in/2-out constraint via Fourier integration:
$$E(G) = \int_{[0, 2\pi)^V} \prod_{e = (u, v) \in E} 2 \cos(\theta_u - \theta_v) \prod_{v \in V} \frac{d\theta_v}{2\pi}.$$
Let $\widetilde{G}$ be any 2-lift of $G$ with sign assignment $\sigma_e \in \{+1, -1\}$: each vertex $v \in V$ splits into $(v^+, v^-)$ with angles $(\theta_v^+, \theta_v^-)$, and each edge $e = (u, v)$ lifts to $\{(u^+, v^+), (u^-, v^-)\}$ if $\sigma_e = +1$ or $\{(u^+, v^-), (u^-, v^+)\}$ if $\sigma_e = -1$. Applying the measure-preserving change of variables $\alpha_v = \theta_v^+ + \theta_v^-$, $\beta_v = \theta_v^+ - \theta_v^-$ on $[0, 2\pi)^2$ and the identity $2 \cos(x) \cdot 2 \cos(y) = 2 \cos(x + y) + 2 \cos(x - y)$ gives, for each lifted edge pair,
$$4 \cos(\theta_u^+ - \theta_v^{\pm}) \cos(\theta_u^- - \theta_v^{\mp}) = 2 \cos(\alpha_u - \alpha_v) + 2 \cos(\beta_u - \sigma_e \beta_v).$$
Expand $\cos(\beta_u - \sigma_e \beta_v) = \cos \beta_u \cos \beta_v + \sigma_e \sin \beta_u \sin \beta_v$ and expand the product over all $e \in E$ into monomials in $\cos(\alpha_u - \alpha_v)$, $\cos \beta_u$, and $\sin \beta_u$. Because $\int_0^{2\pi} \cos^a \beta \sin^b \beta \, d\beta \ge 0$ for every $a, b \ge 0$ (vanishing unless both $a$ and $b$ are even) and $\int_{[0, 2\pi)^V} \prod_e \cos(\alpha_u - \alpha_v) \ge 0$ (the cosine expansion of an edge-spin partition function has all nonnegative coefficients), every term in the expansion of $E(\widetilde{G})$ is $\sigma$-weighted with nonnegative integral; replacing every $\sigma_e$ by $+1$ can only increase or preserve the sum. For $\sigma_e \equiv +1$, $\widetilde{G} = G \sqcup G$ is two disjoint copies of $G$, so
$$E(\widetilde{G}) \le E(G \sqcup G) = E(G)^2.$$

### 2.2 Exact Iterated 2-Lift From $H_{2^r}(0, 4, 5, 28)$ to Standard Cubic Tori $D_{2^{k+r}}$

In the infinite diamond lattice on $\mathbb{Z}^3$, site $A(x,y,z)$ is adjacent to $B(x,y,z)$, $B(x+1,y,z)$, $B(x,y+1,z)$, and $B(x,y,z+1)$. Consider the surjective homomorphism $\phi: \mathbb{Z}^3 \to \mathbb{Z} / M\mathbb{Z}$, $\phi(x,y,z) = 4x + 5y + 28z \pmod M$. Its quotient $\mathbb{Z}^3 / \ker(\phi)$ is the 1D helical graph $H_M(0, 4, 5, 28)$ on $2M$ vertices ($A_t$ adjacent to $B_t, B_{t+4}, B_{t+5}, B_{t+28} \bmod M$). Define the three integer vectors
$$v_1 = (5, -4, 0), \qquad v_2 = (7, 0, -1), \qquad v_0 = (-1, 1, 0).$$
One checks directly that $\phi(v_1) = 0$, $\phi(v_2) = 0$, $\phi(v_0) = 1$, and $\det(v_1, v_2, v_0) = +1$, so $\{v_1, v_2, v_0\}$ is a unimodular $\mathbb{Z}$-basis of $\mathbb{Z}^3$, and $\ker(\phi) = \mathbb{Z} v_1 + \mathbb{Z} v_2 + M \mathbb{Z} v_0$.

Set $M = 2^r$. For any integer $k \ge 0$, doubling $v_1$ $(k+r)$ times, $v_2$ $(k+r)$ times, and $2^r v_0$ $k$ times produces the sublattice
$$2^{k+r} \mathbb{Z} v_1 + 2^{k+r} \mathbb{Z} v_2 + 2^{k+r} \mathbb{Z} v_0 = (2^{k+r} \mathbb{Z})^3$$
via exactly $3k + 2r$ successive 2-lifts! Hence the standard cubic periodic diamond torus $D_{2^{k+r}}$ ($N = 2 \cdot (2^{k+r})^3$ vertices) is an exact $(3k + 2r)$-fold 2-lift of $H_{2^r}(0, 4, 5, 28)$, giving
$$E(D_{2^{k+r}})^{1 / N} \le E(H_{2^r})^{1 / (2 \cdot 2^r)}.$$

### 2.3 Transfer Matrix, Arrow-Reversal Symmetry, and Exact `uint64` Collatz–Wielandt

Shifting the B-site index by $B'_t := B_{t + 4}$ rewrites the four edges from $A_t$ as offsets $(-4, 0, 1, 24)$, which form three FIFO queues of lengths $(L_1, L_2, L_3) = (4, 1, 24)$ with total cut-width $W = 29$ bits and conserved Hamming weight (arrow flux) $K \in \{0, 1, \dots, 29\}$. Thus $E(H_M) = \operatorname{Tr}(T^M) = \sum_{K=0}^{29} \operatorname{Tr}(T_K^M)$, where each $T_K$ is an entrywise nonnegative $\{0, 1\}$-matrix of dimension $\binom{29}{K}$ with every row sum in $\{1, 2, 3\}$. Reversing all arrow orientations (bitwise complement on all 29 bits) conjugates $T_K$ to $T_{29 - K}$, so $T_{29-K}$ and $T_K$ have identical spectra and we need only certify $K \in \{0, 1, \dots, 14\}$.

For every $K \in \{0, \dots, 14\}$, `run.py` constructs a strictly positive integer vector $v^{(K)} \in \{1, \dots, 2^{28}\}^{n_K}$ and evaluates in exact `uint64` arithmetic the exact Collatz–Wielandt maximum ratio
$$\frac{\mathrm{num}_K}{\mathrm{den}_K} = \max_{1 \le i \le n_K} \frac{(T_K v^{(K)})_i}{v^{(K)}_i}.$$
Since $1 \le v^{(K)}_i \le 2^{28}$ and each row has at most $3$ nonzero entries, $(T_K v^{(K)})_i \le 3 \cdot 2^{28}$ and cross-multiplications satisfy $(T_K v^{(K)})_i \cdot \mathrm{den} \le 3 \cdot 2^{56} < 2^{58} < 2^{64}$, ruling out integer overflow completely. Let $\mu := \max_{0 \le K \le 14} \mathrm{num}_K / \mathrm{den}_K$. Since $D_K^{-1} T_K D_K$ ($D_K = \operatorname{diag}(v^{(K)})$) has every row sum $\le \mu$, induction yields $(D_K^{-1} T_K^M D_K) \mathbf{1} \le \mu^M \mathbf{1}$ and hence $\operatorname{Tr}(T_K^M) = \operatorname{Tr}(D_K^{-1} T_K^M D_K) \le n_K \mu^M$. Summing over all $K \in \{0, \dots, 29\}$ gives $E(H_{2^r}) \le 2^{29} \mu^{2^r}$. Letting $k \to \infty$ gives $w \le 2^{29 / (2 \cdot 2^r)} \mu^{1/2}$ for every $r \ge 1$, and letting $r \to \infty$ gives
$$w \le \sqrt{\mu}.$$
For $W = 29$, the dominant sector $K = 14$ ($n_{14} = 77{,}558{,}760$) certifies $\mu = 31760 / 13914$ (with all $K \in \{0, \dots, 13\}$ strictly smaller), yielding $w \le \sqrt{31760 / 13914} \le 1.510825295$ in 50-digit outward-rounded `mpmath.iv` arithmetic.

---

## 3. Error Analysis, Verification, and Disclosure

- **Exact arithmetic:** All lower-bound polymer counts are exact Python integers, all weights are exact `fractions.Fraction` objects, and the lower-bound integral and exponential are certified with outward-rounded 50-digit `mpmath.iv` intervals. All upper-bound Collatz–Wielandt certificates are verified in exact overflow-free `uint64` arithmetic across all 15 inequivalent flux sectors $K = 0 \dots 14$, with the final square root outward-rounded in 50-digit `mpmath.iv`.
- **Cross-platform margin:** `claim.json` claims `["1.5068047", "1.51083"]`, leaving a deterministic `3.1e-8` floor margin below `1.506804731` and a `4.7e-6` margin above `1.510825295` to absorb any minor `float32` iteration differences across x86-64/ARM64 BLAS/SIMD builds while preserving exact `uint64` soundness of whatever positive witness vector is produced.
- **Resource profile:** Verified on 1 CPU core (`OPENBLAS_NUM_THREADS=1`, `OMP_NUM_THREADS=1`, `MKL_NUM_THREADS=1`): ~129 s wall time (~30 s lower bound, ~99 s upper bound across all 15 sectors), ~871 MiB peak RSS (`0.85 GiB`).
- **Independent audits:** Verified against an independent 6-part audit suite checking AST/sandbox hygiene, brute-force 2-lift inequalities on 4-regular graphs, unimodular basis inversion, brute-force $E(H_M) = \sum_K \operatorname{Tr}(T_K^M)$ and arrow reversal on small helical quotients, brute-force $E(G) = (3/2)^N Z_{\mathrm{even}}(G)$ and marked-pairing disjointness on a 29-vertex diamond patch, independent naive DFS cross-check of MITM trail counts, and blind fault injection on the `uint64` certifier.
- **Model, tools, and references:** Developed using Antigravity with Gemini, Python 3.12 standard library, `numpy==2.2.6`, and `mpmath==1.3.0`. Background problem context from [Left to Solve: `diamond-lattice-ice-residual-entropy`](https://lefttosolve.com/physics/p/diamond-lattice-ice-residual-entropy), Pauling (1935), Lieb & Wu (1972), Schrijver (1983), Las Vergnas (1990), and Kolafa (2014). No unrefereed bounds are cited as inputs to the proof.

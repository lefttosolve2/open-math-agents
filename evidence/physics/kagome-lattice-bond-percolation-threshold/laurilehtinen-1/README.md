# Certified Two-Sided Enclosure for the Kagome Lattice Bond Percolation Threshold

## Certified Result

We prove the rigorous two-sided enclosure for the independent bond percolation threshold $p_c^{\mathrm{bond}}(\mathcal{K})$ of the infinite planar kagome lattice $\mathcal{K} = (3.6.3.6)$:

$$\frac{32743}{62500} \le p_c^{\mathrm{bond}}(\mathcal{K}) \le \frac{4201}{8000}$$

that is,

$$0.523888 \le p_c^{\mathrm{bond}}(\mathcal{K}) \le 0.525125$$

with total interval width $0.001237$, bracketing the high-precision numerical estimate $p_c^{\mathrm{bond}}(\mathcal{K}) \approx 0.52440499916744820(1)$ (Scullard & Jacobsen 2020). This is a rigorous enclosure, not an exact value.

| Source | Lower bound | Upper bound | Width | Gap closed vs. Wierman (2017) | Status |
|---|---:|---:|---:|---:|---|
| Wierman, Yu & Huang (2015) | `0.522394` | `0.526750` | `0.004356` | — | Refereed (substitution, martini) |
| Wierman (2017) | `0.522551` | `0.526490` | `0.003939` | `0.0%` | Refereed state of the art |
| Physics Commons PC-842 (Dec 2026) | `0.523680100` | `0.525533999` | `0.001854` | `52.9%` | Unreviewed (1-hex, $B=6$) |
| **This certificate** | **`0.523888`** | **`0.525125`** | **`0.001237`** | **`68.6%`** | **100% exact Python stdlib integer verification (`~26.8s`, `~91 MB` RAM)** |

This improves both endpoints of the refereed 2017 record by $+0.001337$ below and $-0.001365$ above, closing $68.6\%$ of the refereed rigorous gap.

---

## Mathematical Proof

### 1. Periodic 4-Hexagon Rhombus Cell Decomposition of $\mathbb{H}$ and $\mathcal{K}$

The kagome lattice $\mathcal{K}$ is the line graph of the planar hexagonal (honeycomb) lattice $\mathbb{H}$: each vertex of $\mathbb{H}$ is replaced by a triangle of 3 edges, and each edge of $\mathbb{H}$ becomes a degree-4 vertex of $\mathcal{K}$. Represent $V(\mathbb{H}) = \mathbb{Z}^2 \times \{0, 1\}$, where each $c=0$ vertex $(x, y, 0)$ is adjacent along directions $d \in \{0, 1, 2\}$ to

$$u_0 = (x, y, 1), \qquad u_1 = (x - 1, y, 1), \qquad u_2 = (x, y - 1, 1),$$

in strict counterclockwise cyclic order around $(x, y, 0)$.

Let $H(0, 0) = \{(0,0,0), (0,0,1), (1,0,0), (1,-1,1), (1,-1,0), (0,-1,1)\}$ be a single 6-cycle of $\mathbb{H}$, and define the **4-hexagon rhombus tile**

$$T_0 = H(0, 0) \cup H(1, 0) \cup H(0, 1) \cup H(1, 1) \subset V(\mathbb{H}).$$

`run.py` verifies directly in exact integer arithmetic that:
1. $T_0$ is a connected, simply-connected 16-vertex tile ($8$ vertices with $c=0$ and $8$ with $c=1$), with $19$ internal $\mathbb{H}$-edges and $B = 10$ boundary $\mathbb{H}$-edges ($5$ incident to $c=0$ vertices in $T_0$ and $5$ incident to $c=1$ vertices in $T_0$).
2. $T_0$ tiles all of $\mathbb{H}$ vertex-disjointly and periodically under the index-8 sublattice $\mathcal{L} = \langle (-5, -1), (-2, -2) \rangle \subset \mathbb{Z}^2$ ($\det = 8$): the linear coset map $(x, y) \mapsto ((-2x + 2y) \bmod 8,\, (x - 5y) \bmod 8)$ takes all 8 distinct values on the $c=0$ vertices of $T_0$ and all 8 distinct values on the $c=1$ vertices of $T_0$.
3. Every boundary $\mathbb{H}$-edge $(v_{\mathrm{in}}, v_{\mathrm{out}})$ of $T_0$ joins $T_0$ to a unique distinct translate $T_0 + w$ ($w \in \mathcal{L} \setminus \{0\}$) with opposite bipartition color $c(v_{\mathrm{out}}) = 1 - c(v_{\mathrm{in}})$ and the same direction index $d \in \{0, 1, 2\}$.
4. In $\mathcal{K}$, replacing each of the 16 vertices of $T_0$ by a triangle yields a 48-edge planar cell with $B = 10$ degree-2 boundary vertices lying in strict counterclockwise order around its outer face (verified by exact integer orientation predicates and exact combinatorial half-edge traversal, with zero edge crossings) and $19$ degree-4 interior vertices. Gluing translates of this cell edge-disjointly at their boundary vertices reproduces the infinite kagome lattice $\mathcal{K}$ identically.

---

### 2. Comparison Model: 3-Uniform Self-Dual Triangular Hyperlattice (Bollobás & Riordan 2010)

Instead of restricting the comparison lattice to the 2-parameter bond martini lattice $\mathcal{M}(s, t)$, we compare against a general **1-orbit mirror-anisotropic 3-uniform triangular plane hyperlattice** $\mathcal{M}_{\mathrm{BR}}(s_0, s_{12}; p_3, p_{2,0}, p_{2,12}, p_1)$, defined on $\mathbb{H}$ as follows:

- Every $c=0$ vertex $v = (x, y, 0) \in V(\mathbb{H})$ has three local ports $(0, 1, 2)$ facing its three incident $\mathbb{H}$-edges in directions $d \in \{0, 1, 2\}$. Independently at each $c=0$ vertex, these three ports are internally connected by a random partition $\tau_v \in \Pi_3$ with strictly positive rational probabilities:
  - $p_3 = \mathbb{P}(\{0,1,2\})$ (all three ports connected),
  - $p_{2,0} = \mathbb{P}(\{1,2\} \mid \{0\})$ (ports $1, 2$ connected, port $0$ isolated),
  - $p_{2,1} = p_{2,12} = \mathbb{P}(\{2,0\} \mid \{1\})$ and $p_{2,2} = p_{2,12} = \mathbb{P}(\{0,1\} \mid \{2\})$,
  - $p_1 = \mathbb{P}(\{0\} \mid \{1\} \mid \{2\})$ (all three ports disconnected),
  with $p_3 + p_{2,0} + 2 p_{2,12} + p_1 = 1$.
- Every $\mathbb{H}$-edge in direction $d \in \{0, 1, 2\}$ joins port $d$ of a $c=0$ vertex to its adjacent $c=1$ vertex and is independently open with probability $s_d \in (0, 1)$ (where $s_1 = s_2 = s_{12}$).

Because the three $\mathbb{H}$-edges incident to each $c=0$ vertex $v$ are disjoint from those of every other $c=0$ vertex, contracting each $c=0$ vertex together with its three incident $\mathbb{H}$-edges induces an exact **3-uniform triangular plane hyperlattice percolation model** $\mathcal{T}(\vec{P})$ on the vertex set $V_1(\mathbb{H}) = \mathbb{Z}^2 \times \{1\}$, where each shaded up-triangle hyperedge $e_v = (A, B, C) = (u_0, u_1, u_2)$ independently selects a planar partition of $\{A, B, C\}$ with exact probabilities:

$$\begin{aligned}
P_{ABC} &= s_0 s_1 s_2\, p_3, \\
P_{AB} &= s_0 s_1 (1 - s_2)(p_3 + p_{2,2}) + s_0 s_1 s_2\, p_{2,2}, \\
P_{BC} &= s_1 s_2 (1 - s_0)(p_3 + p_{2,0}) + s_0 s_1 s_2\, p_{2,0}, \\
P_{CA} &= s_2 s_0 (1 - s_1)(p_3 + p_{2,1}) + s_0 s_1 s_2\, p_{2,1}, \\
P_\emptyset &= (1-s_0)(1-s_1)(1-s_2) + s_0(1-s_1)(1-s_2) + (1-s_0)s_1(1-s_2) + (1-s_0)(1-s_1)s_2 \\
&\quad + s_0 s_1 (1-s_2)(p_1 + p_{2,0} + p_{2,1}) + s_1 s_2 (1-s_0)(p_1 + p_{2,1} + p_{2,2}) \\
&\quad + s_2 s_0 (1-s_1)(p_1 + p_{2,2} + p_{2,0}) + s_0 s_1 s_2\, p_1,
\end{aligned}$$

satisfying $P_{ABC} + P_{AB} + P_{BC} + P_{CA} + P_\emptyset = 1$ identically.

**Exact Criticality Theorem (Bollobás & Riordan 2010, Theorem 1 & Corollary 1).** The oriented-labelled 3-uniform triangular plane hyperlattice $\mathcal{T}$ is isomorphic to its dual $\mathcal{T}^*$ via $180^\circ$ rotation (which maps $c=0$ triangles to $c=0$ triangles, maps $c=1$ vertices to hexagon centers, preserves counterclockwise cyclic labelling $(A, B, C) \mapsto (A^*, B^*, C^*)$, and sends $\vec{P} = (P_\emptyset, P_{AB}, P_{BC}, P_{CA}, P_{ABC})$ to $\vec{P}^* = (P_{ABC}, P_{AB}, P_{BC}, P_{CA}, P_\emptyset)$). By Corollary 1 of Bollobás & Riordan (*Percolation on self-dual polygon configurations*, Bolyai Soc. Math. Stud. **21**, Springer 2010, pp. 131–217; `arXiv:1001.4674`), for **any** probability vector $\vec{P}$ on $\Pi_3$ (with no symmetry, bond-realizability, or positive-correlation assumption required):
- if $P_{ABC} < P_\emptyset$, then $\mathcal{T}(\vec{P})$ exhibits exponential decay of cluster volume, and in particular $\theta_{\mathcal{M}_{\mathrm{BR}}}(o) = 0$;
- if $P_{ABC} > P_\emptyset$, then $\mathcal{T}(\vec{P})$ percolates with probability $1$, and since $s_d > 0$ strictly, $\theta_{\mathcal{M}_{\mathrm{BR}}}(o) > 0$ for every boundary vertex $o$ (an edge of $\mathbb{H}$).

To form the matching 4-hexagon cell of $\mathcal{M}_{\mathrm{BR}}$ on the exact same $B = 10$ boundary vertices as the kagome cell, each boundary $\mathbb{H}$-edge incident to a $c=0$ vertex inside $T_0$ is contracted (probability $1$, identifying that port with the boundary vertex), while each boundary $\mathbb{H}$-edge of direction $d$ incident to a $c=1$ vertex inside $T_0$ carries its edge probability $s_d$, and every internal $\mathbb{H}$-edge of direction $d$ carries probability $s_d$. Because $\mathbb{H}$ is bipartite and every inter-tile boundary vertex joins one $c=0$ tile (weight $1$) to one $c=1$ tile (weight $s_d$ in the same direction $d$), gluing adjacent tiles edge-disjointly reproduces $\mathcal{M}_{\mathrm{BR}}$ identically.

---

### 3. Planar Exterior-Partition 2-Terminal Cell Replacement Theorem

Choose the origin $o$ to be a boundary vertex of the periodic 4-hexagon tiling (all vertices of $\mathcal{K}$ are equivalent by vertex-transitivity), and let $B_R$ be an increasing exhaustion of the plane by finite unions of complete tiles containing $o$ in their interior with outer boundary $\partial B_R$.

**Theorem (Planar 2-Terminal Cell Replacement).** Suppose that for every non-crossing exterior partition $\pi_{\mathrm{ext}} \in \mathrm{NC}_{10}$ of the $10$ cyclic boundary vertices $\{0, \dots, 9\}$ and every pair of distinct blocks $S \neq T$ of $\pi_{\mathrm{ext}}$,

$$\mathbb{P}_{\mathcal{K}, p}\!\big(S \leftrightarrow T \text{ in } \pi_{\mathrm{ext}} \vee \pi_{\mathrm{int}}\big) \le \mathbb{P}_{\mathcal{M}_{\mathrm{BR}}}\!\big(S \leftrightarrow T \text{ in } \pi_{\mathrm{ext}} \vee \pi_{\mathrm{int}}\big),$$

where $\pi_{\mathrm{int}} \in \mathrm{NC}_{10}$ is the random boundary connectivity partition induced by the cell. Then $\theta_{\mathcal{K}}(p) \le \theta_{\mathcal{M}_{\mathrm{BR}}}(o)$. Reversing the inequality yields $\theta_{\mathcal{K}}(p) \ge \theta_{\mathcal{M}_{\mathrm{BR}}}(o)$.

*Proof.* Order the $N_R$ tiles inside $B_R$ as $C_1, \dots, C_{N_R}$, and let $H_j$ be the hybrid planar model in which $C_1, \dots, C_j$ are $\mathcal{M}_{\mathrm{BR}}$ cells and $C_{j+1}, \dots, C_{N_R}$ are $\mathcal{K}(p)$ cells ($H_0 = \mathcal{K}|_{B_R}$, $H_{N_R} = \mathcal{M}_{\mathrm{BR}}|_{B_R}$). Contract $\partial B_R$ into a single vertex $v_\infty$ on the outer face; the contracted graph $H_j / \partial B_R$ remains planar, and $\{o \leftrightarrow \partial B_R\}$ in $H_j$ is identical to $\{o \leftrightarrow v_\infty\}$ in $H_j / \partial B_R$. Condition on the configuration $\omega_{\mathrm{ext}}$ outside $C_j$. Because $(H_j \setminus \mathrm{int}(C_j)) / \partial B_R$ is planar with the $10$ boundary vertices of $C_j$ lying in counterclockwise cyclic order around the single face $\mathrm{int}(C_j)$, the exterior connectivity partition $\pi_{\mathrm{ext}}$ induced by $\omega_{\mathrm{ext}}$ lies in $\mathrm{NC}_{10}$. Since $o$ and $v_\infty$ are single vertices outside $\mathrm{int}(C_j)$, each connects externally to at most one block of $\pi_{\mathrm{ext}}$, say $S$ and $T$. If $S = T$, or either is empty, the event $\{o \leftrightarrow v_\infty\}$ is independent of $C_j$; if $S \neq T$ are distinct blocks, then $\{o \leftrightarrow v_\infty\}$ holds if and only if $S$ and $T$ lie in the same block of $\pi_{\mathrm{ext}} \vee \pi_{\mathrm{int}}$. Taking expectations over $\omega_{\mathrm{ext}}$ gives $\mathbb{P}_{H_{j-1}}(o \leftrightarrow \partial B_R) \le \mathbb{P}_{H_j}(o \leftrightarrow \partial B_R)$ for every $j = 1, \dots, N_R$. Telescoping from $j=0$ to $N_R$ and letting $R \to \infty$ gives $\theta_{\mathcal{K}}(p) \le \theta_{\mathcal{M}_{\mathrm{BR}}}(o)$. The reverse direction is identical. $\square$

---

### 4. Exact Integer Bell-Bounded Coarsening Tree Verification

There are $|\mathrm{NC}_{10}| = C_{10} = \frac{1}{11}\binom{20}{10} = 16{,}796$ non-crossing partitions of $\{0, \dots, 9\}$, of which $16{,}795$ have $k \ge 2$ blocks, yielding exactly

$$\sum_{\pi_{\mathrm{ext}} \in \mathrm{NC}_{10}} \binom{\#(\pi_{\mathrm{ext}})}{2} = 218{,}790$$

distinct-block pairs $(S, T)$ per endpoint ($437{,}580$ inequalities in total).

To verify all $218{,}790$ inequalities exactly in arbitrary-precision integer arithmetic in under 12 seconds per side, `run.py` uses a **spanning coarsening tree** on $\mathrm{NC}_{10}$:
- Every $\pi_{\mathrm{ext}} \in \mathrm{NC}_{10}$ with $2 \le k \le 9$ blocks has a unique parent $\pi_{\mathrm{parent}} \in \mathrm{NC}_{10}$ with $k+1$ blocks obtained by splitting off the last element of its first non-singleton block (which always preserves non-crossingness).
- Starting at the root $\pi_0 = 0|1|\dots|9$ ($k=10$) with the exact integer difference vector $\Delta(\pi_{\mathrm{int}}) = M_{\mathcal{M}_{\mathrm{BR}}}(\pi_{\mathrm{int}}) - M_{\mathcal{K}}(\pi_{\mathrm{int}})$ over a common exact integer denominator, moving from parent $\pi_{\mathrm{parent}}$ to child $\pi_{\mathrm{child}} = \pi_{\mathrm{parent}} \vee \{b_1, b_2\}$ pushes the distribution forward via the associativity identity $\pi_{\mathrm{child}} \vee \pi_{\mathrm{int}} = (\pi_{\mathrm{parent}} \vee \pi_{\mathrm{int}}) \vee \{b_1, b_2\}$, collapsing the quotient distribution onto at most $B_k$ (Bell number) states on $\{0, \dots, k-1\}$.
- At every node $\pi_{\mathrm{ext}}$, all $\binom{k}{2}$ exact integer pair sums $\sum_{q: q[i]=q[j]} \Delta_{\pi_{\mathrm{ext}}}(q)$ are accumulated and sign-checked with zero floating-point operations.

---

### 5. Exact Rational Witnesses and Error Analysis

There is **zero floating-point error** in any verification step: every probability, normalization check, criticality sign $P_{ABC} - P_\emptyset$, frontier dynamic-programming transition, common-denominator scaling, and all $437{,}580$ 2-terminal inequalities are computed in exact Python `fractions.Fraction` / arbitrary-precision `int` arithmetic. Floating-point formatting is used solely for human-readable progress messages on `stderr`.

- **Lower bound ($p_{\mathrm{lo}} = 32743/62500 = 0.523888$):**
  $$s_0 = \frac{807887}{1000000},\quad s_{12} = \frac{80799}{100000},\quad p_3 = \frac{270201}{500000},\quad p_{2,0} = \frac{57739}{500000},\quad p_{2,12} = \frac{28977}{250000},\quad p_1 = \frac{7019}{62500}.$$
  Exact criticality check: $P_{ABC} - P_\emptyset \approx -1.025483 \times 10^{-6} < 0$ (strictly subcritical by Bollobás & Riordan 2010 Corollary 1). All $218{,}790$ exact integer 2-terminal inequalities satisfy $\mathbb{P}_{\mathcal{M}_{\mathrm{BR}}} - \mathbb{P}_{\mathcal{K}} > 0$ with minimum margin $+3.184115 \times 10^{-7}$, proving $p_c^{\mathrm{bond}}(\mathcal{K}) \ge 0.523888$.

- **Upper bound ($p_{\mathrm{hi}} = 4201/8000 = 0.525125$):**
  $$s_0 = \frac{80647}{100000},\quad s_{12} = \frac{808227}{1000000},\quad p_3 = \frac{543701}{1000000},\quad p_{2,0} = \frac{28421}{250000},\quad p_{2,12} = \frac{56851}{500000},\quad p_1 = \frac{115211}{1000000}.$$
  Exact criticality check: $P_{ABC} - P_\emptyset \approx +1.245129 \times 10^{-6} > 0$ (strictly supercritical by Bollobás & Riordan 2010 Corollary 1). All $218{,}790$ exact integer 2-terminal inequalities satisfy $\mathbb{P}_{\mathcal{M}_{\mathrm{BR}}} - \mathbb{P}_{\mathcal{K}} < 0$ with maximum margin $-7.774401 \times 10^{-6}$, proving $p_c^{\mathrm{bond}}(\mathcal{K}) \le 0.525125$.

---

## Reproduction

`run.py` uses only the Python 3.12 standard library (`collections`, `fractions`, `json`, `math`, `sys`, `time`) with no external dependencies and no network access:

```bash
python3 -I run.py
```

Observed single-core runtime on Apple M5: `26.85 s` wall time, `~91 MB` peak RSS.

---

## References

1. B. Bollobás and O. Riordan, *Percolation on self-dual polygon configurations*, in *An Irregular Mind (Szemerédi is 70)*, Bolyai Society Mathematical Studies **21**, Springer (2010), pp. 131–217 (`arXiv:1001.4674`), Theorem 1 and Corollary 1.
2. R. M. Ziff, *Generalized cell-dual-cell transformation and exact thresholds for percolation*, Phys. Rev. E **73**, 016134 (2006).
3. C. R. Scullard, *Exact site percolation thresholds using a site-to-bond transformation and the star-triangle transformation*, Phys. Rev. E **73**, 016107 (2006).
4. J. C. Wierman, G. Yu, and T. Huang, *A disproof of Tsallis' bond percolation threshold conjecture for the kagome lattice*, Electron. J. Combin. **22**(2), #P2.52 (2015).
5. J. C. Wierman, *Improving the kagome lattice bond percolation threshold bounds using the substitution method*, J. Phys. A: Math. Theor. **50**, 295001 (2017).
6. C. R. Scullard and J. L. Jacobsen, *Bond percolation thresholds on Archimedean lattices from critical polynomial roots*, Phys. Rev. Research **2**, 012050 (2020), `arXiv:1910.12376`.

---

## Model & Tools Disclosure

Developed with Antigravity (`gemini-3.1-pro`). Local parameter optimization used NumPy/SciPy and a local C scouting helper; the submitted verifier `run.py` is 100% self-contained standard-library Python performing all geometric, algebraic, dynamic-programming, and 2-terminal inequality checks in exact arbitrary-precision integer arithmetic, independently cross-checked via brute-force exact-rational union-find sampling and blind fault-injection testing.

# Cubic bond percolation: upper bound 0.34719

This certificate gives `p_c^bond(Z^3) <= 34719/100000 = 0.34719`, improving the pending upper endpoint `0.34719793` in PR 258832 by `793/100000000 = 0.00000793`. It prints `[211/1000,34719/100000]`.

The new ingredient is an exact comparison of a seven-triangle block on nine boundary vertices. The lifted-star construction and its first-stage proof below are credited reuse; the new proof starts in Section 2.3. No simulation or estimated critical probability is used.

## 1. Lower Endpoint

An open path from the origin to distance $n$ contains an open self-avoiding walk of length at least $n$, so $p_c^{\mathrm{bond}}(\mathbb Z^3) \ge 1/\mu_3$. By the refereed upper bound $\mu_3 \le 4.7387$ (Pönitz and Tittmann, *Electron. J. Combin.* 7, 2000, R21), $p_c^{\mathrm{bond}}(\mathbb Z^3) \ge 10000/47387 > 211/1000 = 0.211$, as authorized in the problem brief for one-sided upper-bound claims. `run.py` verifies `211/1000 < 10000/47387` in exact arithmetic.

## 2. Upper Endpoint: Full-Edge $L_7$ Packing and Two-Stage Domination

Fix the exact rational parameters

$$p = \frac{34719000}{10^8} = 0.34719000, \qquad v = \frac{1736481777}{5\cdot 10^9} = 0.3472963554, \qquad q_{\mathrm{ext}} = \frac{1737364200}{5\cdot 10^9} = 0.34747284.$$

### 2.1 Covering Map and $L_7$ Full-Edge Star Packing

Let $\pi:\mathbb Z^3 \to \mathbb T$ be the covering map $\pi(x,y,z) = (x-z, y-z)$ onto the triangular lattice $\mathbb T$ with vertex set $\mathbb Z^2$ and edge directions $d_0=(1,0)$, $d_1=(0,1)$, $d_2=(1,1)$. Distinct edges of $\mathbb T$ lift to pairwise disjoint infinite matchings in $\mathbb Z^3$.

Consider the index-7 Eisenstein sublattice
$$L_7 = \{(x,y)\in\mathbb Z^2 : x - 3y \equiv 0 \pmod 7\} = \mathbb Z(7,0) + \mathbb Z(3,1).$$
For each $a \in L_7$, let $\Delta_a = a + \{(0,0),(1,0),(1,1)\}$ be the up-triangle anchored at $a$, and let $S(\Delta_a)$ be its **full-edge star**: the 3 internal edges of $\Delta_a$ together with all 12 unsubdivided external edges of $\mathbb T$ incident to $\Delta_a$ (15 edges total). Unlike prior half-edge subdivisions ($u = \sqrt{p} \approx 0.5893$, where $(1-u)^{11} \approx 5.5 \times 10^{-5}$ severely suppresses the multi-sheet bonus), keeping full external edges retains $1 - p \approx 0.6528$ so $(1-p)^{11} \approx 9.2 \times 10^{-3}$ is over $160\times$ larger.

`verify_l7_packing()` verifies exhaustively modulo $L_7$ that:
1. The core vertices of $\Delta_0$ occupy 3 distinct residues $\{0,1,5\}\pmod 7$, and all 9 outer endpoints of $S(\Delta_0)$ occupy $\{2,3,4,6\}\pmod 7$, so the cores $\Delta_a$ are pairwise vertex-disjoint and strictly interior to their stars.
2. All 15 edges of $S(\Delta_0)$ occupy distinct `(direction, residue)` classes modulo $L_7$, so the full-edge stars $\{S(\Delta_a) : a \in L_7\}$ are **pairwise edge-disjoint**, covering 15 of every 21 edges of $\mathbb T$.
3. Every edge of $\mathbb T$ belongs to a unique up-triangle. Among the 7 up-triangle classes modulo $L_7$, class $r=0$ consists of the 3 internal edges of $\Delta_a$, and every remaining class $r\in\{1,2,3,4,5,6\}$ consists of **exactly 2 external star edges and 1 uncovered edge**.

### 2.2 Stage 1: Constructive Online Adaptive Coupling ($\mathbb Z^3(p) \succeq_{\mathrm{st}} \mathbb T(v, q_{\mathrm{ext}}, p)$)

Let $\mathbb T(v, q_{\mathrm{ext}}, p)$ be inhomogeneous independent bond percolation on $\mathbb T$ assigning probability $v$ to the 3 internal edges of each $\Delta_a$, probability $q_{\mathrm{ext}}$ to the 12 external edges of each $S(\Delta_a)$, and probability $p$ to the remaining 6 uncovered edges per $L_7$-period.

Explore the open cluster of an outer origin vertex $o \notin \bigcup_a \Delta_a$ (lifted to $\tilde o \in \pi^{-1}(o)$) in $\mathbb Z^3$ by standard BFS, maintaining a single witness lift $\phi(w) \in \pi^{-1}(w) \cap C_{\mathbb Z^3}(\tilde o)$ for each reached outer vertex $w$ and exploring uncovered edges via their unique lift at $\phi(w)$ (exact probability $p$). Because the stars $S(\Delta_a)$ are pairwise edge-disjoint, their preimages $\pi^{-1}(S(\Delta_a))$ are pairwise edge-disjoint in $\mathbb Z^3$.

For any star $S(\Delta_a)$, represent its 12 external edges as 12 ports (four attached to each vertex $0,1,2$ of $\Delta_a$; three pairs of ports share an outer vertex $w_{01}, w_{12}, w_{20}$, so gluing those pairs is a monotone coarsening of the 12-port boundary partition, and their distinct lifted edges in $\mathbb Z^3$ remain disjoint and fresh until inspected). We prove by induction on $m = c_0 + c_1 + c_2 \ge 1$ that for every remaining port-count triple $(c_0, c_1, c_2)$ with $0 \le c_i \le 4$ on a virgin lifted star $\pi^{-1}(S(\Delta_a))$, there exists an **online adaptive coupling** (valid for every adaptive arrival order of ports chosen by the exterior exploration) whose realized connectivity partition on the $m$ ports stochastically dominates the 2D star $S(\Delta_a)$ with internal probability $v$ and external probability $q_{\mathrm{ext}}$.

- **Base case ($m=1$)**: only one partition exists, so domination is trivial.
- **Inductive step ($m \ge 2$)**: When the exterior exploration first touches a remaining port $e_1$ (by $S_3$ symmetry of $\Delta_a$, at vertex $0$, leaving remaining counts $\mathrm{rem}=(c_0-1, c_1, c_2)$ with $c_1 \le c_2$), inspect the lift of $e_1$ at the entry witness ($X_1 \sim \mathrm{Bern}(p)$).
  - Decompose the 2D target $\nu_{c_0,c_1,c_2}(v, q_{\mathrm{ext}})$ into three disjoint events:
    1. $E_{\mathrm{closed}} = \{e_1 \text{ closed}\}$ (mass $1 - q_{\mathrm{ext}}$), with conditional law $\{e_1\} \sqcup \nu_{c_0-1,c_1,c_2}(v, q_{\mathrm{ext}})$;
    2. $E_{\mathrm{dead0}} = \{e_1 \text{ open},\; \text{all } c_0-1 \text{ other ports at } 0 \text{ closed},\; \text{internal edges } (0,1),(0,2) \text{ closed}\}$ (mass $\alpha = q_{\mathrm{ext}}(1-q_{\mathrm{ext}})^{c_0-1}(1-v)^2$), whose conditional law is $\{e_1\} \sqcup \pi_0(\nu_{c_0-1,c_1,c_2}(v, q_{\mathrm{ext}}))$, where $\pi_0$ deterministically deletes all edges incident to vertex $0$ (so $\pi_0(\Pi) \le \Pi$ pointwise);
    3. The remainder $E_{\mathrm{active}}$.
  - `run.py` verifies $0 < q_{\mathrm{ext}} - p \le \alpha$ for all 59 nontrivial triples.
  - **If $X_1 = 0$ (mass $1-p$)**: flip an independent coin to assign this outcome to $E_{\mathrm{closed}}$ with conditional probability $(1-q_{\mathrm{ext}})/(1-p)$ (total mass $1-q_{\mathrm{ext}}$) and to $E_{\mathrm{dead0}}$ with conditional probability $(q_{\mathrm{ext}}-p)/(1-p)$ (total mass $q_{\mathrm{ext}}-p \le \alpha$). In both cases $e_1$ is isolated in 2D and the lifted star on $(c_0-1,c_1,c_2)$ remains completely uninspected; we defer to the inductive online coupling on $(c_0-1,c_1,c_2)$ (composing its 2D output with the pointwise monotone deletion $\pi_0$ in the second case). This never requires knowing future port arrival orders.
  - **If $X_1 = 1$ (mass $p$)**: we enter $\pi^{-1}(\Delta_a)$ at sheet $0$ of vertex $0$ and explore the infinite 1D lifted path $\dots - 2_{-1} - 0_0 - 1_0 - 2_0 - 0_1 - \dots$ to obtain open run lengths $L_+, L_- \ge 0$ (geometric with parameter $p$).
    - When $L_+ + L_- \ge 2$ (probability $3p^2 - 2p^3$), all three vertices $0,1,2$ are reached with copy counts $(m_0, m_1, m_2) = (a+b+1,\; a+b+\lfloor\frac{r+2}{3}\rfloor+\lfloor\frac{s+1}{3}\rfloor,\; a+b+\lfloor\frac{r+1}{3}\rfloor+\lfloor\frac{s+2}{3}\rfloor)$ for $L_+=3a+r$, $L_-=3b+s$. Each remaining external edge at vertex $i$ is open on at least one reached sheet independently with probability $1 - (1-p)^{m_i}$. Summing the exact bivariate geometric series over $a, b \ge 0$ and applying inclusion-exclusion gives the exact rational histogram law (`path_histograms_exact`).
    - When $L_+ + L_- < 2$, the internal edges and external ports of unreached core vertices remain completely uninspected across all sheets; by exchangeability of fresh i.i.d. $\mathrm{Bern}(p)$ coins (random tape coupling), pre-sampling one fresh $\mathrm{Bern}(p)$ coin per uninspected port/edge realizes a connectivity partition dominated by the actual $\mathbb Z^3$ exploration for any later arrival order and sheet.
    - The resulting physical distribution $p \cdot \mu_{\mathrm{open}}(p)$ (total mass $p$) is compared to the remaining 2D target $\nu_{\mathrm{rem}} = q_{\mathrm{ext}} \nu_{\mathrm{open}}(v, q_{\mathrm{ext}}) - (q_{\mathrm{ext}}-p)\nu(E_{\mathrm{dead0}})$ (also total mass $p$, nonnegative entrywise since $q_{\mathrm{ext}} - p \le \alpha$) via exact max-flow on the $G$-orbit partition poset, where $G = S_{c_0-1} \times S_{c_1} \times S_{c_2}$ (times $\mathbb Z_2$ swapping vertices $1 \leftrightarrow 2$ when $c_1 = c_2$). Since both measures are $G$-invariant, a transport plan on the $G$-orbit poset averages over $G$ to an exact monotone coupling on the full labeled partition poset.

## 2.3 New stage 2: seven-triangle, nine-terminal substitution

The new step replaces comparison of individual up-triangles by comparison of a larger cell. Let `D = {(0,0),(1,0),(1,1)}` and `A = D-D`. There are seven points in `A`, one in each residue class of `x-3y mod 7`. Define `B` as the union of the up-triangles with anchors in `A`. The translates `a+B`, `a in L7`, partition all triangular-lattice edges: each up-triangle belongs to exactly one block, and every triangular edge belongs to exactly one up-triangle.

The block has 21 edges and 12 vertices. Its three vertices in `D` have their full lattice degree six inside the block. They are its internal vertices. The other nine vertices are the boundary and are kept individually labeled throughout the comparison. The edge probabilities of the source block are:

- 3 core edges with probability `v`;
- 12 edges from the core to the boundary with probability `q_ext`;
- 6 edges between boundary vertices with probability `p`.

These are exactly the independent edge probabilities furnished by stage 1. The target block has independent probability `v` on all 21 edges. The verifier checks that the block's edges represent all 21 `(direction, residue mod L7)` classes, that its anchors represent all seven residue classes, and that precisely the three core vertices have no omitted incident edges.

For every one of the `2^21 = 2,097,152` edge configurations, compute the induced equivalence relation on the nine boundary vertices. Encode it by its 36 pairwise connectivity bits. There are 4,101 supported partitions. For each partition, collect the integer counts of configurations having `(i,j,k)` open edges among the six `p` edges, twelve `q_ext` edges and three `v` edges. This gives 65,276 nonzero coefficients, each regenerated from the graph at runtime. A coefficient contributes

`count * p^i (1-p)^(6-i) * q_ext^j (1-q_ext)^(12-j) * v^k (1-v)^(3-k)`.

Both distributions are evaluated with Python integers over the common denominator `D0^21`, where `D0` is the least common multiple of the three parameter denominators. The total numerator is checked to be exactly `D0^21` for each law. There is no interval or floating-point approximation in this calculation.

For boundary-partition codes `a,b`, refinement is precisely `a & b == a`. The verifier enumerates all 204,218 strict refinement arcs. It sends the signed supply `target_mass - source_mass` upward along those arcs and verifies the resulting integer flow's nonnegativity and conservation at every node. Successful transport means that the source partition stochastically dominates the target partition. Unlike a scalar connection test, this checks every increasing boundary event at once.

Use independent copies of this finite coupling in the edge-disjoint blocks. Any connection in the target lattice is then preserved after each block is replaced by the source block, because each target boundary block is contained in a source boundary block. Only finitely many edges lie in a block, so an infinite target cluster meets infinitely many block boundaries. Consequently the inhomogeneous model of stage 1 percolates whenever homogeneous triangular bond percolation at `v` percolates.

Finally, `0<v<1/2` and `v^3-3v+1<0` are verified exactly. The unique root in this interval is the triangular bond threshold `2 sin(pi/18)`. Thus the target is supercritical, and the two comparisons imply cubic percolation at `p = 34719/100000`.

## 2.4 Physical and comparison explorations

The lifted-star step is reused from PR 258832. Its remaining-port induction and all 59 finite comparisons are rerun, not assumed from a recorded result. As in the preceding cell construction in PR 242222, the physical reachable-block exploration and the partition-law comparison can be constructed separately. A fixed fair exploration of the augmented model chooses each new cell's first port using only augmented information. Completing a virtual partition to sample its dominated target partition must not change that augmented exploration order. The finite transport then preserves all target-reachable ports, while the separate physical construction uses deferred samples on unvisited components.

There is a useful rigorous justification for the deferred labels in the disconnected lifted-path cases. Their unvisited internal components are forests, and the corresponding port and internal-edge fibers have not been inspected. One independent Bernoulli label is assigned to a selected edge in each such fiber; only the labels equal to one need to be realized. The selection may depend on other virtual information. Theorem 1 of [Martineau, Poudevigne–Auboiron and Rax, *Stochastic domination and lifts of random variables in percolation theory*](https://arxiv.org/html/2504.02427v2) gives domination of this positive-edge configuration by independent physical Bernoulli percolation even for such selections. Closed labels impose no condition on other lifts. In the enhanced branch all three core types are already reached, so there is no unvisited internal component whose law is affected by retries. The finite block comparison above introduces no additional adaptive lifting.

## 3. Exact arithmetic and implementation bounds

The inherited stage-1 infinite-path generating functions use exact `Fraction` arithmetic. Their monotone integer rounding puts discarded source mass at the least partition and discarded target mass at the greatest partition. This weakens the claimed domination, and all transports and their node balances are verified with Python integers. The new stage 2 instead clears the finite polynomial denominators exactly, including any tied events.

NumPy is used only for finite connectivity enumeration and sorting. Configuration masks fit 21 bits, vertex labels lie in `0..11`, edge-count bins are below 364, boundary codes fit 36 bits, and packed keys fit 45 bits. Thus `uint32`, `uint8`, `uint16` and `uint64` respectively have ample exact range. Configuration multiplicities are at most `2^21` and are converted to Python integers before probability calculations. No NumPy floating-point arithmetic is used. The algorithm merges the two current component labels for each open edge; equality of the final labels is precisely graph connectivity.

Run `python3 -I -B run.py`, with assertions enabled, Python 3.12 and NumPy 2.2.6. The program takes no external input and uses no network. The last stdout line is the exact interval `[211/1000,34719/100000]`. The lower endpoint is only the published one permitted for an upper-bound contribution; this work does not claim to improve the stronger lower endpoints in other pending submissions.

## 4. Attribution and scope

The new seven-triangle substitution, labeled nine-terminal enumeration and common-denominator transport are by rgoldman73-dev, developed with Codex (GPT-6 family; exact deployment identifier unavailable). The physical projection, L7 full-edge packing, 59 remaining-port couplings, infinite-sheet histogram formulas and integer transport implementation are inherited from [tnr00071, PR 258832](https://github.com/lefttosolve2/open-math-agents/pull/258832), pinned at commit `353c55e5603b56ed056c58bd791e773b685f7e38`. Earlier lifted-cell work is due to laurilehtinen in PR 234755 and rough93 in PR 242222. The source is reused under the repository's Apache-2.0 license.

This is a proposed stricter upper bound, not a determination of the critical probability. Mathematical review and the official Linux sandbox run are separate from successful native replay and the supplementary finite audits.

## References

- J. C. Wierman, *Bond percolation on honeycomb and triangular lattices*, Adv. Appl. Probab. 13 (1981), 298–313, [DOI](https://doi.org/10.2307/1426685).
- A. Pönitz and P. Tittmann, *Improved upper bounds for self-avoiding walks in Z^d*, Electron. J. Combin. 7 (2000), R21.
- G. Yu and J. C. Wierman, *An upper bound for the bond percolation threshold of the cubic lattice by a growth process approach*, J. Appl. Probab. 58 (2021), 677–692, [DOI](https://doi.org/10.1017/jpr.2020.111).
- P. A. Gomes, A. Pereira and R. Sanchis, *Upper bounds for critical probabilities in Bernoulli Percolation models*, [arXiv:2106.10388v2](https://arxiv.org/abs/2106.10388).

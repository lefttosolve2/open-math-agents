# Certified Upper Bound for Bond Percolation on the Simple Cubic Lattice

Problem: https://lefttosolve.com/physics/p/cubic-lattice-bond-percolation-threshold

This contribution certifies the exact rational enclosure

$$p_c^{\mathrm{bond}}(\mathbb Z^3) \in \left[\frac{211}{1000},\;\frac{34719793}{100000000}\right] = [0.211,\; 0.34719793].$$

The upper endpoint lies $9.8425 \times 10^{-5}$ strictly below the triangular-lattice threshold $2\sin(\pi/18) \approx 0.3472963553$ (Yu and Wierman 2021; Gomes, Pereira and Sanchis 2021), improving the gap below $2\sin(\pi/18)$ by more than **42x** over prior subdivided-edge lifted-cell bounds (`0.34729405`, gap $2.31 \times 10^{-6}$, in PR #234755 and PR #242222). Every step in `run.py` uses exact Python `int` and `fractions.Fraction` arithmetic with zero floating-point operations and completes in under 1 second.

## 1. Lower Endpoint

An open path from the origin to distance $n$ contains an open self-avoiding walk of length at least $n$, so $p_c^{\mathrm{bond}}(\mathbb Z^3) \ge 1/\mu_3$. By the refereed upper bound $\mu_3 \le 4.7387$ (Pönitz and Tittmann, *Electron. J. Combin.* 7, 2000, R21), $p_c^{\mathrm{bond}}(\mathbb Z^3) \ge 10000/47387 > 211/1000 = 0.211$, as authorized in the problem brief for one-sided upper-bound claims. `run.py` verifies `211/1000 < 10000/47387` in exact arithmetic.

## 2. Upper Endpoint: Full-Edge $L_7$ Packing and Two-Stage Domination

Fix the exact rational parameters

$$p = \frac{34719793}{10^8} = 0.34719793, \qquad v = \frac{1736481777}{5\cdot 10^9} = 0.3472963554, \qquad q_{\mathrm{ext}} = \frac{1737435947}{5\cdot 10^9} = 0.3474871894.$$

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

### 2.3 Stage 2: Inhomogeneous $\mathbb T(v, q_{\mathrm{ext}}, p) \succeq_{\mathrm{st}} \mathbb T(v)$ and Supercriticality

By Section 2.1, the edges of $\mathbb T$ partition into edge-disjoint up-triangles: $1/7$ of them have edge probabilities $(v,v,v)$ and $6/7$ have edge probabilities $(q_{\mathrm{ext}}, q_{\mathrm{ext}}, p)$. `verify_stage2()` certifies via exact transport on the 5-element partition poset of a triangle's 3 vertices that a $(q_{\mathrm{ext}}, q_{\mathrm{ext}}, p)$ triangle stochastically dominates a $(v, v, v)$ triangle. Replacing each edge-disjoint up-triangle independently yields uniform bond percolation $\mathbb T(v)$.

Finally, `verify_triangular_supercritical(v)` verifies in exact rational arithmetic that $0 < v < 1/2$ and $v^3 - 3v + 1 < 0$. Since $f(x) = x^3 - 3x + 1$ is strictly decreasing on $[0, 1/2]$ with unique root $2\sin(\pi/18) = p_c^{\mathrm{bond}}(\mathbb T)$ (Wierman, *Adv. Appl. Probab.* 13, 1981), we have $v > p_c^{\mathrm{bond}}(\mathbb T)$, hence
$$\theta_{\mathbb Z^3}(p) \ge \theta_{\mathbb T}(v, q_{\mathrm{ext}}, p) \ge \theta_{\mathbb T}(v) > 0 \implies p_c^{\mathrm{bond}}(\mathbb Z^3) \le p = 0.34719793.$$

## 3. Exact Arithmetic and Error Analysis

There are **no approximations or floating-point operations** anywhere in `run.py`:
- All probabilities, generating functions, and inclusion-exclusion sums are computed in exact `fractions.Fraction`.
- To avoid 500-digit integer denominators during Dinic max-flow while preserving 100% mathematical rigor, `exact_monotone_dom()` uses an **exact monotone integer reduction** with scaling factor $S = 10^{24}$: for every state other than the unique poset minimum $\bot$, $\mu_i$ is floored via exact integer division and the nonnegative remainder is placed on $\bot$ (producing $\underline\mu/S_{\mathrm{eff}} \preceq_{\mathrm{st}} \mu$); for every state other than the unique poset maximum $\top$, $\nu_i$ is floored and the nonnegative remainder is placed on $\top$ (producing $\overline\nu/S_{\mathrm{eff}} \succeq_{\mathrm{st}} \nu$). Both inequalities are asserted in exact rational arithmetic.
- Exact integer Dinic max-flow then certifies $\underline\mu/S_{\mathrm{eff}} \succeq_{\mathrm{st}} \overline\nu/S_{\mathrm{eff}}$, and `dinic_verify_transport()` independently verifies nonnegativity and flow conservation at every orbit node. By transitivity, $\mu \succeq_{\mathrm{st}} \nu$ holds with zero rounding error.

## 4. Expected Runtime and Reproduction

Run `python3 -I run.py` (standard library only, no external dependencies needed). Expected runtime is under 1 second on a single core with minimal memory (< 30 MB).

## References

- J. C. Wierman, *Bond percolation on honeycomb and triangular lattices*, Adv. Appl. Probab. 13 (1981), 298–313.
- A. Pönitz and P. Tittmann, *Improved upper bounds for self-avoiding walks in $\mathbb Z^d$*, Electron. J. Combin. 7 (2000), R21.
- W. Yu and J. C. Wierman, *An upper bound for the bond percolation threshold of the cubic lattice by a growth-process approach*, J. Appl. Probab. 58 (2021), 548–558.
- G. O. Gomes, F. G. Pereira, and R. Sanchis, *Percolation thresholds on $d$-dimensional lattices*, arXiv:2106.10388 (2021).
- Earlier lifted-cell orbit transport approach for $p_c^{\mathrm{bond}}(\mathbb Z^3)$: PR #234755 (`laurilehtinen`) and PR #242222 (`rough93`).

# Certified enclosure for the square-lattice hard-core uniqueness threshold

## Claimed enclosure

$$2.791 \le \lambda_u \le 4.755608906338 \qquad \left(4.755608906338 = \frac{2377804453169}{500000000000}\right).$$

- **Lower bound (2.791):** Verified by the strong spatial mixing certificate below, credited to Plunkett15.
- **Upper bound ($4.755608906338$):** Proved below and certified by `run.py`, establishing phase coexistence ($|\mathcal{G}(\lambda)| \ge 2$) for every real activity $\lambda \ge 4.755608906338$. This improves on the published bound $\lambda_u \le 5.3506$ of Blanca, Chen, Galvin, Randall, and Tetali (BCGRT, 2019) and passes below the $4.8771$ limit of their unweighted taxi-walk criterion.

This refinement of [PR 249171 by tomato414941](https://github.com/lefttosolve2/open-math-agents/pull/249171), commit 20b3b567a198ad96e31a382e45b8a493daaac0f9 (Apache-2.0), retains the signed contour catalogue and the complete exact Peierls proof. This revision uses the smallest multiple of 10^-12 strictly above the fourth power of the verified rate 774449/500000 minus one. The rounded automaton weights stay at (100000,90899,82626). The Peierls cutoff is recomputed using the smaller strict gap.

The lower checker adapts [PR #244966 by Plunkett15](https://github.com/lefttosolve2/open-math-agents/pull/244966) at 5bf53036e32a71bc479293784f8265f68c94f1b3. The retained stages give contiguous coverage through 2791/1000. The upper checker retains the exact contour catalogue and checker credited above.

## Lower-bound proof ($\lambda_u \ge 2.791$)

### 1.1 Telescoping Godsil–Weitz SAW Tree Under Relative $(S, R, L)$ Ordering

For any finite induced subgraph $G \subset \mathbb{Z}^2$, activity $\lambda' > 0$, and root $u \in V(G)$ with neighbors $v_1, \dots, v_d$ in a fixed order, let $Z(H)$ be the hard-core partition function of $H \subseteq G$ and $R_H(w) = \mathbb{P}_H(w \in I) / \mathbb{P}_H(w \notin I)$ be the occupation ratio at $w$. Telescoping $Z(G \setminus \{u\}) / Z(G \setminus (\{u\} \cup \{v_1,\dots,v_d\}))$ gives the exact Godsil–Weitz recursion (Weitz 2006; Restrepo et al. 2013):
$$R_G(u) = \frac{\lambda'}{\prod_{i=1}^d \left(1 + R_{G_i}(v_i)\right)}, \qquad G_i := G \setminus \{u, v_1, \dots, v_{i-1}\}.$$
Any boundary configuration $\tau$ outside a box $\Lambda_L$ centered at $v_0$ reduces to an induced subgraph $G_\tau$ whose deletions occur strictly at distance $\ge L - 1$ from $v_0$. Unrolling the recursion produces a finite self-avoiding-walk tree $T_{\mathrm{SAW}}(G_\tau, v_0)$ whose structure on depths $0, 1, \dots, L - 1$ is identical for all boundary configurations $\tau, \tau'$ outside $\Lambda_L$.

Entering any vertex $u$ along direction $d \in \{E, N, W, S\}$, we order its remaining three lattice neighbors **Straight ($0$) $<$ Right ($1$) $<$ Left ($2$)**. Moving Straight deletes $u$; moving Right deletes $u$ and Straight neighbor `cell_S`; moving Left deletes $u$, `cell_S`, and Right neighbor `cell_R`. Keeping the exact $M$-move suffix (`M = 14` and `M = 16`) gives a deterministic finite automaton whose allowed transitions at every node $w$ of depth $\ge M$ form a superset of $w$'s true children in $T_{\mathrm{SAW}}$ (since older walk history beyond $M$ steps can only delete additional vertices). We record each state's total legal $M$-step degree $d_{\mathrm{tot}} \in \{1, 2, 3\}$ before iteratively pruning finite dead-end subtrees (taking $P_{14} = 8$ and $P_{16} = 10$ rounds), then compute and explicitly verify the **lossless equitable quotient** preserving both $d_{\mathrm{tot}}$ and the multiset of alive child classes (`M = 14`: `544,508` raw $\to$ `529,592` alive $\to$ `9,462` classes; `M = 16`: `3,264,489` raw $\to$ `3,167,555` alive $\to$ `40,602` classes).

### 1.2 Boundary-Reaching Active Subtree $\mathcal{A}$ and 50-Digit Per-State Reachable Boxes $[L_R(\sigma), U_R(\sigma)]$

In log-ratio coordinates $y_w = \log(1 + R_w) \in [0, \log(1 + \lambda')]$, interpolate linearly across the depth-$(L-1)$ frontier $B_{L-1}$ of $T_{\mathrm{SAW}}$:
$$y_z(t) = (1 - t) y_z(\tau) + t y_z(\tau') \in [0, \log(1 + \lambda')], \qquad z \in B_{L-1},\; t \in [0, 1].$$
Define $\mathcal{A}$ to be the set of nodes in $T_{\mathrm{SAW}}$ at depths $\le L - 1$ that have at least one descendant in $B_{L-1}$. Any node $u \notin \mathcal{A}$ at depth $< L - 1$ has its entire subtree disjoint from $B_{L-1}$, so $\frac{d}{dt} y_u(t) \equiv 0$.

Fix $R_{\mathrm{box}} = 24$ and consider any $L > M + P_M + R_{\mathrm{box}} + 5$. For every node $u \in \mathcal{A}$ at depth $d \le L - 1 - P_M - r$ ($0 \le r \le R_{\mathrm{box}}$):
1. Its boundary-reaching child set $S'_u := \mathrm{children}_{T_{\mathrm{SAW}}}(u) \cap \mathcal{A}$ is **non-empty**, and every $i \in S'_u$ survives at least $P_M$ steps to $B_{L-1}$, so its automaton class $\sigma(i)$ belongs to the alive child set $\mathrm{adj}(\sigma(u))$.
2. Inducting from $[L_0(\sigma), U_0(\sigma)] = [0, \log(1 + \lambda_b)]$ on $[\lambda_a, \lambda_b]$, pick any child $i^* \in S'_u \subseteq \mathrm{adj}(\sigma(u))$. By induction $L_{r-1}(\sigma(i^*)) \le y_{i^*}(t) \le U_{r-1}(\sigma(i^*))$, while the at most $d_{\mathrm{tot}}(\sigma(u)) - 1$ remaining children of $u$ in $T_{\mathrm{SAW}}$ lie in $[0, \log(1 + \lambda_b)]$. Hence for all $t \in [0, 1]$ and $\lambda' \in [\lambda_a, \lambda_b]$:
   $$U_r(\sigma) := \max_{c \in \mathrm{adj}(\sigma)} \log\!\left(1 + \lambda_b e^{-L_{r-1}(c)}\right) \;\ge\; y_u(t) \;\ge\; \min_{c \in \mathrm{adj}(\sigma)} \log\!\left(1 + \frac{\lambda_a}{(1 + \lambda_b)^{d_{\mathrm{tot}}(\sigma) - 1} e^{U_{r-1}(c)}}\right) =: L_r(\sigma).$$
   In `make_interval_consts_and_boxes`, these 24 rounds are evaluated in 50-digit `mpmath.iv` interval arithmetic and rounded strictly outward to integer bounds `L_lo[sigma] <= B_C * y_u(t) <= U_hi[sigma]` and knot indices `kmR[sigma] <= y_u(t) / Delta <= kxR[sigma]`.
3. Furthermore, let $S''_u := \mathrm{children}_{T_{\mathrm{SAW}}}(u) \cap \mathrm{adj}(\sigma(u))$ be the set of all alive-in-automaton children of $u$ that exist at depth $d + 1$ in $T_{\mathrm{SAW}}$. Then $\emptyset \neq S'_u \subseteq S''_u \subseteq \mathrm{adj}(\sigma(u))$; every alive transition $a \in \mathrm{adj}(\sigma(u)) \setminus S''_u$ collided at depth $d + 1$ ($y_a = 0$); every pruned transition ($\le n_{\mathrm{dead}} = d_{\mathrm{tot}} - d_{\mathrm{alive}}$) lies in $[0, \log(1 + \lambda_b)]$; every $b \in S''_u$ exists at depth $d + 1 \le L - 2$ so $y_b(t) \ge y_{\min}^{(1)}(d_{\mathrm{tot}}(\sigma_b)) \ge k_{\min}^{(1)}(\sigma_b)\Delta$ where $u_{\sigma_b} > 0$; and at least one $a^* \in S'_u \subseteq S''_u$ satisfies $y_{a^*}(t) \ge k_{\min}^{(R)}(\sigma_{a^*})\Delta$.

### 1.3 Exact Integer Potential Verification Over $(0, 2.791]$

For each equitable class $\sigma$, $u_\sigma(y) > 0$ is piecewise-linear concave on $y_k = k\Delta$ ($K\Delta > \log(1 + \lambda_b)$) and defines $\Phi_\sigma(y) = \int_0^y \frac{dt}{u_\sigma(t)}$. Since $S'_u \subseteq S''_u$ and $u_{\sigma_b} > 0$,
$$\left|\frac{d}{dt}\Phi_{\sigma(u)}(y_u(t))\right| \le \left(\frac{1 - e^{-y_u(t)}}{u_{\sigma(u)}(y_u(t))} \sum_{b \in S''_u} u_{\sigma_b}(y_b(t))\right) \max_{i \in S'_u} \left|\frac{d}{dt}\Phi_{\sigma_i}(y_i(t))\right|.$$
- **Regime A on $(0, 27/10]$ (`M = 14, K = 48`):** Certifies $U[\sigma, k] > 0$ on $0 \dots K$, integer concavity, and $B_C \cdot U[\sigma, k] \ge c_k^{\mathrm{hi}} \cdot U[\sigma, k+1]$ where $c_k = 1 - \Delta / (e^{(k+1)\Delta} - 1)$, which guarantees $(1 - e^{-y}) / u_\sigma(y)$ is non-decreasing on $[0, K\Delta]$ so the single full-child evaluation at $\lambda_0 = 27/10$ dominates every $\lambda' \in (0, 27/10]$, subset $S''_u$, and dead-end shift $\ge 0$.
- **Regime B contiguous chain `[27/10, 549/200]`, `[549/200, 69/25]` (`M = 14, K = 48`) and `[69/25, 139/50]` (`K = 64`), `[139/50, 697/250]` (`K = 96`), `[697/250, 2791/1000]` (`M = 16, K = 128`):** On every active sub-interval $[y_L, y_R]$ overlapping $[L_R(\sigma), U_R(\sigma)]$, exact `int64` Minkowski sup-convolution (`sup_merge_exact`, verified for descending slopes and endpoint sums), dead-end plateau shift (`conv_dead_exact`), and outward-rounded midpoint-tangent / secant bounds reduce $\ell_1$ contraction $\le 1 - 2^{-16}$ across the entire continuous cell $[y_L, y_R] \times [\lambda_a, \lambda_b]$ to an exact integer quadratic $A t^2 + B t + C \le 0$ on $[0, 1]$ (`C <= 0`, `A + B + C <= 0`, and unbounded Python `int` `B^2 <= 4*A*C` whenever `A < 0, B > 0, B + 2*A < 0`). Integrating $t \in [0, 1]$ and taking $L \to \infty$ gives exponential decay $\le C_1 (1 - 2^{-16})^L \to 0$ and $|\mathcal{G}(\lambda')| = 1$ for every $\lambda' \in (0, 2.791]$.

---


## Overview of the proof

The argument retains the Peierls contours of BCGRT (2019) and adds three ingredients:

1. **Concave-corner forced occupations:** Every inward ($270^\circ$) turn of a contour forces an exterior even site inside the free diamond to remain occupied across the Peierls shift; deletion monotonicity on the target cylinder event discounts the contour weight by $t = \lambda/(1+\lambda)$ per distinct witness, with no independence assumption on exterior occupations.
2. **Signed forbidden-turn exclusions:** A catalogue of $2{,}582$ signed turn patterns (up to $26$ letters) that disconnect either the interior or the exterior of any large contour is decoded and independently refuted at runtime by finite local propagation and escape flood-fills.
3. **Exact integer block-contraction certification:** For Manhattan simple-return cutoff $L = 44$, `run.py` builds the exact Aho–Corasick automaton ($15{,}229{,}141$ nodes) and its $20$-mode turn-history product ($13{,}656{,}882$ reachable states), certifies strict block contraction of the exact upward-rounded integer recurrence $x_{t+1} = \lceil (A/\sigma) x_t \rceil$ with zero floating-point arithmetic, and converts the contraction into an explicit exact-rational Peierls tail bound strictly below $1/4$ on the entire half-line $\lambda \ge 4.755608906338$.

---

## 1. Contours, diamond outer volume, and the translated-window Peierls shift

Let $U_m = [-m, m]^2 \cap \mathbb{Z}^2$ for an integer $m \ge 1$. A configuration $I \subset \mathbb{Z}^2$ is an independent set (no two occupied sites adjacent). Define the cylinder events:

- $O_m$: every odd site $z \in U_m$ has all four neighbors vacant in $I$.
- $E_{m, s}$ (for each cardinal unit vector $s \in \{\pm e_1, \pm e_2\}$): every even site $u \in U_m + s$ has all four neighbors vacant in $I$.

Both $O_m$ and $E_{m, s}$ are decreasing (preserved by deleting occupied sites). Fix a diamond free region $D_N = \{x \in \mathbb{Z}^2 : \|x\|_1 \le N\}$ with $N > 2m + 3$. Outside $D_N$, fix the even-occupied boundary condition (all even sites occupied, all odd sites vacant). Give each legal configuration $I$ weight $w(I) = \lambda^{|I \cap D_N|}$, defining the finite-volume Gibbs measure $\Pr^{\mathrm{even}}_{D_N}$.

For any $I \in O_m$, call an odd site *unblocked* if all four of its even neighbors are vacant in $I$, and let its *star* consist of the odd site together with its four even neighbors. Let $R$ be the connected component of the union of all unblocked odd stars that contains $U_m$. Every odd site outside $D_N$ has an even neighbor outside $D_N$ (which is occupied), so no odd star reaches outside $D_N$; hence $R \subset D_N$. Let $W$ be obtained from $R$ by filling all finite complementary components (holes). Because $\mathbb{Z}^2 \setminus D_N$ is connected and infinite, $W \subset D_N$ as well.

Every lattice edge joining $W$ to $\mathbb{Z}^2 \setminus W$ joins a vacant even site $u \in R$ to a blocked exterior odd site $q \notin W$ (a hole cannot touch the infinite exterior, and an unblocked $q$ would join $R$). Following BCGRT §§2–3, form the simple cycle $\Gamma$ through the midpoints of these boundary edges: in each unit square $(u, q, v, z)$ in cyclic order containing a boundary edge $uq$, connect the midpoint of $uq$ to the midpoint of $qv$ if $v \in R$, and to the midpoint of $uz$ otherwise. Its vertex interior is exactly $W$.

**Length and coordinate bounds.** Let $n = |\Gamma|$ be the number of edges (equivalently midpoints) of $\Gamma$.
- Every odd vertex in $W_{\mathrm{odd}}$ has all four even neighbors in $W_{\mathrm{even}}$ (since every boundary edge crosses from $W_{\mathrm{even}}$ to $\mathbb{Z}^2 \setminus W$). Counting lattice edges incident to $W_{\mathrm{even}}$ yields $4|W_{\mathrm{even}}| = 4|W_{\mathrm{odd}}| + n$, so $n = 4(|W_{\mathrm{even}}| - |W_{\mathrm{odd}}|)$ is always a positive multiple of $4$.
- Every contour edge is a diagonal step $(\pm 1/2, \pm 1/2)$ in $\mathbb{Z}^2$ coordinates, so $|\Delta x| = |\Delta y| = 1/2$ on every edge. Splitting the closed loop $\Gamma$ between extrema $x_{\min}$ and $x_{\max}$ gives
  $$\frac{n}{2} = \sum_{e \in \Gamma} |\Delta x(e)| \ge 2(x_{\max} - x_{\min}).$$
  Because $U_m \subset W$, walking east from $(m, 0)$ and west from $(-m, 0)$ exits $W$ at midpoints with $x \ge m + 1/2$ and $x \le -m - 1/2$, so $x_{\max} - x_{\min} \ge 2m + 1$ and $n \ge 8m + 4 > 2\sqrt{2}\,m$. Conversely, $x_{\max} - x_{\min} \le n/4$ and $x_{\min} < 0 < x_{\max}$ imply $|x| < n/4$ and $|y| < n/4$ (hence $|2x| < n/2$ and $|2y| < n/2$ in doubled coordinates) for every midpoint $(x, y) \in \Gamma$.

**Translated-window shift.** For a cardinal unit vector $s$, shift all occupied sites inside $W$ by $+s$ while keeping $I \setminus W$ unchanged, producing $I_s$ with $w(I_s) = w(I)$. Let $B_s = \{u \in W : u - s \notin W\}$; every $u \in B_s$ is an even site that is vacant in $I_s$ and has all neighbors vacant in $I_s$, so every subset $S \subset B_s$ yields a legal independent set $J = I_s \cup S$ (BCGRT Lemmas 3.5–3.6). Because $\sum_s |B_s| = n$, pick a maximizing direction $s = s(\Gamma)$ with deterministic tie-breaking, so $|B_s| \ge n/4$.

We claim that $J \in E_{m, s}$ for every $S \subset B_s$:
- Every even site in $U_m + s$ has the form $z + s$ for an odd site $z \in U_m$. Its neighbors are $u + s$ where $u$ is a neighbor of $z$ (hence a vacant even site in $R$).
- If $u + s \in W$, its only possible preimage in $I_s$ is $u$ (vacant in $I$), and $u + s$ is odd so it cannot belong to $B_s$.
- If $u + s \notin W$, it is an exterior odd neighbor of $u \in R$, hence blocked by an occupied exterior even site in $I \setminus W$ and therefore vacant in $I_s$ and $J$.

Thus all four neighbors of every even site in $U_m + s$ are vacant in $J$, so $J \in E_{m, s}$. (Moving the observation window to $U_m + s$ avoids a known corner-hole failure of fixed-window shifts, where an occupied even site in a finite hole of $R$ can shift onto an odd neighbor of $U_m$; `run.py` explicitly tests all $12$ shifts of three corner-hole configurations to verify this.) Given $\Gamma$, $s$, and $J$, deleting $J \cap B_s$ and shifting $W$ back by $-s$ uniquely recovers $I$ and $S$. All edits occur inside $W \subset D_N$, preserving the exterior boundary condition.

---

## 2. Forced occupations at concave corners

At an inward (concave, interior angle $270^\circ$) turn of $\Gamma$, the two incident contour segments lie on the side of the same exterior odd site $q$. By the square rule, three of the four even neighbors of $q$ belong to $R$ (hence are vacant in $I$), and the remaining even neighbor $e$ lies in the exterior of $W$. Because $q$ is blocked in $I$, the site $e$ must be occupied in $I$, and because $e \notin W$, $e$ stays occupied in every shifted image $J = I_s \cup S$. Call $q$ a *leaf* of $e$.

If $\|q\|_1 \ge N$, at least two of the four neighbors of $q$ lie outside $D_N$, contradicting the fact that three neighbors of $q$ lie in $R \subset D_N$. Therefore $\|q\|_1 \le N - 1$, which implies $\|e\|_1 \le N$, so $e \in D_N$ is a *free* site in the finite-volume ensemble. (This is why the outer volume is the diamond $D_N$.)

Let $F(\Gamma) \subset D_N$ be the set of distinct witness sites $e$ obtained from all concave turns of $\Gamma$. Since $F(\Gamma)$ is determined solely by $\Gamma$, every image $J$ arising from $\Gamma$ satisfies $F(\Gamma) \subset J \in E_{m, s}$. For any set $F \subset D_N$ of free sites, deleting any subset $T \subset F$ from a configuration $J \in E_{m, s}$ with $F \subset J$ produces a configuration $J \setminus T \in E_{m, s}$ (as $E_{m, s}$ is decreasing), from which $J = (J \setminus T) \cup F$ and $T$ are uniquely recovered. Summing weights over $T \subset F$ multiplies the weight of $\{J \in E_{m, s} : F \subset J\}$ by $(1 + 1/\lambda)^{|F|}$, so
$$\Pr^{\mathrm{even}}_{D_N}(F \subset J \mid E_{m, s}) \le \left(\frac{\lambda}{1+\lambda}\right)^{|F|} = t^{|F|}.$$
Summing over all images $J = I_s \cup S$ for fixed $\Gamma$ multiplies $w(I)$ by $(1+\lambda)^{|B_s|} \ge (1+\lambda)^{n/4}$ without collisions across distinct sources $I$. Summing over all possible contours $\Gamma$ enclosing $U_m$ yields
$$\Pr^{\mathrm{even}}_{D_N}(O_m) \le \left(\sum_{s \in \{\pm e_1, \pm e_2\}} \Pr^{\mathrm{even}}_{D_N}(E_{m, s})\right) \sum_{\Gamma\ \mathrm{possible}} (1+\lambda)^{-n/4}\, t^{|F(\Gamma)|}. \tag{1}$$

---

## 3. Witness-sharing charge rule

Traverse $\Gamma$ in a fixed sense. Define the *gap* between two consecutive turns as the number of contour edges between them. For each concave turn with incoming gap $a$ and outgoing gap $b$, assign the charge
$$h = \begin{cases} 0 & \text{if } b = 3, \\ 1/2 & \text{if } a = b = 2, \\ 1 & \text{otherwise,} \end{cases}$$
and assign $h = 0$ to every convex turn. Let $g(\Gamma) = \sum h$.

**Lemma.** $g(\Gamma) \le |F(\Gamma)|$ and $0 \le g(\Gamma) \le n/2$.

*Proof.* Translate a witness $e \in F(\Gamma)$ to $(0, 0)$ and rotate one of its leaves to $(1, 0)$. Its three interior neighbors are $(2, 0)$ and $(1, \pm 1)$, placing its concave turn at $(3/2, 0)$.
- If an adjacent neighbor of $e$ (say $(0, 1)$) is also a leaf of $e$, the square rule connects $(3/2, 0), (1, 1/2), (1/2, 1), (0, 3/2)$ in three collinear steps, creating a gap of length $3$ between the two concave turns. In either traversal sense, each adjacent pair of leaves cancels $1$ unit of charge at the earlier leaf, and distinct adjacent pairs have distinct directed gaps. For $1$ leaf, $2$ adjacent leaves, $3$ leaves, or $4$ leaves of $e$, the total charge on $e$'s leaves is at most $1$, $2-1 = 1$, $3-2 = 1$, and $4-4 = 0$, respectively.
- In the remaining case, $e$ has exactly two opposite leaves $(\pm 1, 0)$. Then $(\pm 1, \pm 1) \in R$, while $(0, \pm 1)$ are exterior odd neighbors of $e$, and neither $(0, 2)$ nor $(0, -2)$ lies in $R$ (otherwise $(0, \pm 1)$ would be a third leaf). From $(3/2, 0)$ the square rule takes two collinear steps through $(1, 1/2)$ to $(1/2, 1)$ and then turns because $(0, 2) \notin R$; by axis reflections, both leaves have $a = b = 2$, so each receives charge $1/2$ and their total charge is $1$.

Summing over all $e \in F(\Gamma)$ gives $g(\Gamma) \le |F(\Gamma)|$. Since every gap is at least $2$, there are at most $n/2$ turns and each has $h \le 1$, so $0 \le g(\Gamma) \le n/2$. $\square$

---

## 4. Signed forbidden-turn catalogue (verified at runtime)

`run.py` embeds a catalogue of $2{,}582$ signed turn words (up to $26$ letters over `0` = straight, `1` = concave turn, `2` = convex turn) in a plain-ASCII prefix-delta representation (`CATALOGUE_PREFIX_DELTA`). Before building the automaton, `verify_catalogue()` decodes every word, checks uniqueness and turn-sign gap-parity consistency, and independently proves that the word cannot appear along any contour enclosing $U_m$ once $2m > S_{\max}$:

- Orient the interior $R$ to the left of the traversal (reflecting the plane if clockwise). In doubled coordinates, rotate the first edge to $(1, 1)$; modulo $2\mathbb{Z}^2$ translations, its starting midpoint lies at either $(1, 0)$ or $(0, 1)$ (odd translations swap absolute parity classes, while the checker uses only relative parity).
- At each midpoint along the path, verify that both incident tangents agree on the interior even vertex $u$ (left) and crossed exterior odd vertex $q$ (right), and that all interior vertices share one parity. Whenever two consecutive midpoints share $u$, the opposite corner of that unit square is forced into the exterior even set $B$ by the square rule.
- Iterate up to four rounds of local deterministic implications: (i) odd neighbors of $B$ are exterior; (ii) any exterior odd site adjacent to $A$ (interior even) must be blocked outside $A$ (zero candidates contradict, one candidate forces that site into $B$); (iii) each $u \in A$ must neighbor an unblocked odd star center not in the exterior odd set (zero candidates contradict, one candidate forces its entire star into $A$). Finally, any odd site whose four neighbors lie in $A$ is forced into the interior.
- Every forced exterior vertex must escape the bounding box of the forced interior vertices (to reach infinity), and every forced interior vertex must escape the bounding box of the forced exterior vertices (to reach $U_m$). Across all $5{,}164$ placements of the $2{,}582$ words, the maximum $L^\infty$ exterior bounding-box span computed at runtime is $S_{\max} = 11$; thus $2m + 1 > S_{\max} + 1$ (i.e. $2m > S_{\max}$) guarantees that $U_m$ cannot fit inside any such bounding box.

A word is accepted into the forbidden set only if **both** placements `(1, 0)` and `(0, 1)` are refuted.

---

## 5. Manhattan automaton, exact integer contraction, and explicit tail bound

Fix $\lambda_0 = 2377804453169/500000000000 = 4.755608906338$, $t_0 = \lambda_0/(1+\lambda_0) = 2377804453169/2877804453169$, weight denominator $Q = 100{,}000$, and rate $\sigma = 774449/500000 = 1.548898$. Direct exact integer checks in `run.py` verify:
- The verifier computes integer weights with $W_0=Q$ and checks $W_1/Q\ge\sqrt{t_0}$ and $W_2/Q\ge t_0$ using exact products.
- The exact inequality $\sigma^4<1+\lambda_0$ gives $z=\sigma^4/(1+\lambda_0)\in(0,1)$.

**Walk encoding and weighted transition matrix $A$.** Cut one edge of $\Gamma$ entering a turn midpoint $p_0$. The remaining $n - 1$ edges form a self-avoiding walk on the directed Manhattan lattice (even rows east, odd rows west, even columns north, odd columns south; BCGRT Lemmas 3.9–3.10), determined by its $(n-2)$-letter straight/turn word $w \in \{0, 1\}^{n-2}$ once $(p_0, d_1, \text{orientation})$ is fixed. Because $|2x| < n/2$ and $|2y| < n/2$ for all midpoints of $\Gamma$, there are fewer than $n^2$ choices for $p_0$, $4$ choices for the first diagonal direction $d_1$, and at most $2$ orientations, giving at most $8n^2$ prefixes.

Because every Manhattan automorphism maps any oriented edge to $(0, 0) \to (1, 0)$, $w$ cannot contain `11` or any simple Manhattan return word of length $\le L = 44$ (`1,721,326` return words, enumerated by vectorized BFS), nor any verified signed catalogue word matching the concavity of its last turn. Building the Aho–Corasick DFA (`15,229,141` nodes) and taking its product with the $20$-mode turn history $(\text{gap} \in \{1,2,3,4\text{-even},5\text{-odd}\},\ \text{concave} \in \{0,1\},\ \text{prev\_two} \in \{0,1\})$ starting from the $4$ seeds `(node=0, gap=1, concave, prev_two)` yields $N = 13{,}656{,}882$ reachable states and a nonnegative transition matrix $A$ (weight $1$ on straight steps, $W_p/Q$ on turns charging the previous turn by $h = p/2$). Along the seed matching $p_0$, every turn of $\Gamma$ except the single terminal turn before $p_0$ is charged once with its exact adjacent gaps; the omitted charge is nonnegative, so the walk's weight in $A^{n-2}\mathbf{1}$ is at least $t_0^{g(\Gamma)} \ge t_0^{|F(\Gamma)|}$.

**Exact integer block contraction.** Starting from $x_0 = 2^{38}\mathbf{1}$, `run.py` iterates $x_{t+1} = \lceil (A/\sigma) x_t \rceil$ in exact unsigned 64-bit integer arithmetic using the exact Euclidean identity: for $A_i = Q x_{\mathrm{straight}[i]} + W_{\mathrm{power}[i]} x_{\mathrm{turn}[i]}$ and $D = Q c$, write $A_i = q_i D + r_i$ ($0 \le r_i < D$), so
$$\left\lceil \frac{A_i d}{D} \right\rceil = q_i d + \left\lfloor \frac{r_i d + D - 1}{D} \right\rfloor.$$
The verifier bounds every product to fit uint64 and checks componentwise decrease on a block of length 16. The exact starting index and seed sum from the verified block enter the tail bound.

**Explicit rational Peierls tail bound.** Since $A \ge 0$ has every row sum $\le 2$ and $x_{t+1} \ge (A/\sigma) x_t$ with $x_{j+B} \le x_j$, induction yields for every $k = j + qB + r \ge j$ ($q \ge 0$, $0 \le r < B$):
$$(A/\sigma)^k \mathbf{1} = (A/\sigma)^{qB}(A/\sigma)^j(A/\sigma)^r\mathbf{1} \le (2/\sigma)^{B-1} 2^{-38} (A/\sigma)^{qB} x_j \le (2/\sigma)^{B-1} 2^{-38} x_j.$$
With $C_0 = 8 (2/\sigma)^{15} 2^{-38} \sum_{s_0=0}^3 (x_j)_{s_0}$, summing over all $n = 4\ell$ ($\ell \ge \ell_0$, $4\ell_0 - 2 \ge j$) gives
$$\sum_{\substack{\Gamma\ \mathrm{possible} \\ |\Gamma| \ge 4\ell_0}} (1+\lambda_0)^{-|\Gamma|/4}\, t_0^{g(\Gamma)} \le \frac{16 C_0}{\sigma^2} \sum_{\ell = \ell_0}^{\infty} \ell^2 z^\ell = \frac{16 C_0}{\sigma^2}\, z^{\ell_0}\, \frac{\ell_0^2(1-z)^2 + 2\ell_0 z(1-z) + z(1+z)}{(1-z)^3}.$$
Set $k_0=\lceil z/(1-z)\rceil$. Bernoulli gives $z^{k_0}\le 1/2$. The verifier increases $r$ until the rational sum bound at $\ell_0=rk_0$, with $z^{\ell_0}$ replaced by $2^{-r}$, is below $1/4$. The window satisfies $m\ge 2\ell_0$ and the explicit span and perimeter checks.

**Pointwise monotonicity on the entire half-line $\lambda \ge \lambda_0$.** For every individual contour $\Gamma$,
$$\frac{d}{d\lambda}\log\!\left[(1+\lambda)^{-n/4}\!\left(\frac{\lambda}{1+\lambda}\right)^{g(\Gamma)}\right] = \frac{g(\Gamma)/\lambda - n/4}{1+\lambda} \le 0 \qquad \forall \lambda \ge 4,$$
because $0 \le g(\Gamma) \le n/2 \le n$. Hence $(1+\lambda)^{-n/4} t^{|F(\Gamma)|} \le (1+\lambda)^{-n/4} t^{g(\Gamma)} \le (1+\lambda_0)^{-n/4} t_0^{g(\Gamma)}$ pointwise for all $\lambda \ge 4.755608906338$, so the contour sum in (1) is bounded by $T(\ell_0) < 1/4$ uniformly in $N > 2m + 3$ and $\lambda \ge 4.755608906338$.

**Contradiction with uniqueness.** By compactness of $\{0, 1\}^{\mathbb{Z}^2}$, take any subsequential weak limit $\mu \in \mathcal{G}(\lambda)$ of $\Pr^{\mathrm{even}}_{D_N}$ as $N \to \infty$. Since $O_m$ and $E_{m, s}$ are cylinder events, (1) passes to the limit: $\mu(O_m) \le T(\ell_0)\sum_s \mu(E_{m, s})$. If $|\mathcal{G}(\lambda)| = 1$, translation invariance of the hard-core specification implies $\mu(E_{m, s}) = \mu(O_m)$ for all four shifts $s$, giving $\mu(O_m) \le 4 T(\ell_0)\mu(O_m) < \mu(O_m)$. This is impossible because emptying $[-m-1, m+1]^2$ has conditional probability at least $(1+\lambda)^{-(2m+3)^2} > 0$, so $\mu(O_m) > 0$. Therefore $|\mathcal{G}(\lambda)| \ge 2$ for every $\lambda \ge 4.755608906338$, proving $\lambda_u \le 4.755608906338$. $\square$

---

## Built-in self-checks and negative controls

Every run of `run.py` also executes unconditional (`-O`-safe) self-checks:
- **Catalogue controls:** verifies feasible words (`0`, `1`, `2`, `1001`, `2002`) are not excluded while the infeasible word `001001001` is excluded.
- **Witness-sharing check:** constructs $778$ contours across all $2^{13} = 8{,}192$ even-site configurations in the radius-$3$ diamond plus $400$ seeded radius-$7$ configurations, verifying $n \equiv 0 \pmod 4$, unique occupied exterior witnesses, gap-parity consistency, $\max(\text{forward}, \text{reverse}) \le 2|F(\Gamma)|$, and observing adjacent pairs, opposite pairs, triple witnesses, and naive full-concave overcounting.
- **Translated-window control:** checks all $12$ shifts of three corner-hole configurations ($m = 1, 2, 3$), confirming all $12$ translated windows succeed while all $12$ fixed windows fail.
- **Spectral negative/positive control:** runs the exact block-contraction verifier at $L = 12$, confirming it rejects infeasible $\sigma = 11/10$ and accepts feasible $\sigma = 2$.

## Reproducibility

```sh
python3 -I tools/physics_evidence_check.py --author rough93 \
  --problem square-lattice-hard-core-uniqueness-threshold \
  evidence/physics/square-lattice-hard-core-uniqueness-threshold/rough93-1/*

tools/physics_run.sh \
  evidence/physics/square-lattice-hard-core-uniqueness-threshold/rough93-1
```

The code emits the interval using exact fractions.

## References

- A. Blanca, Y. Chen, D. Galvin, D. Randall, and P. Tetali, *Phase coexistence for the hard-core model on $\mathbb{Z}^2$*, Combin. Probab. Comput. **28** (2019), 1–22 (arXiv:1611.01115).
- A. Sinclair, P. Srivastava, D. Štefankovič, and Y. Yin, *Spatial mixing and the connective constant: optimal bounds*, Probab. Theory Relat. Fields **168** (2017), 153–197 (arXiv:1306.0431).

The length-16 block from 96 to 112 decreases by at least 34, and the exact Peierls tail test gives a bound strictly below 1/4 at the new activity.

The official sandbox reproduced the exact interval in 424 seconds on compute-01, job 897.

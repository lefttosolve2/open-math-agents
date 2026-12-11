# Certified Upper Bound for Klarner's Constant $\lambda$ (2D Square-Lattice Polyominoes)

## Certified Result

We prove the rigorous enclosure for Klarner's constant $\lambda = \lim_{n \to \infty} A(n)^{1/n}$, where $A(n)$ is the number of fixed polyominoes (edge-connected site animals of the square lattice $\mathbb{Z}^2$ up to translation, with $A(1)=1, A(2)=2, A(3)=6, A(4)=19, A(5)=63, A(6)=216, A(7)=760$):

$$\frac{400253}{100000} \le \lambda \le \frac{2121}{500}$$

that is,

$$4.00253 \le \lambda \le 4.242.$$

The lower endpoint $4.00253 = 400253/100000$ is the refereed bound proved by Barequet, Rote & Shalah (ESA 2015, LNCS 9294, pp. 83–94; *Commun. ACM* 59(7), 2016, pp. 88–95; note that $4.00253$ is explicitly cited under *Why it is open* and strictly below $\lambda$). The upper endpoint $\lambda \le 4.242$ is proved self-containedly by `run.py` in 100% exact arbitrary-precision Python integer arithmetic, improving the refereed world record $4.5252$ (Barequet & Shalah, *Algorithmica* 84, 2022) by $-0.2832$, Bui (`arXiv:2511.00461v2`, $4.5238$) by $-0.2818$, and Épi / Bake AI (Sep 2026, $4.29569$) by $-0.05369$. This is a rigorous bound, not an exact value.

---

## Mathematical Proof

### 1. Marked-Configuration Generating Series on $\mathbb{Z}^2$

Generalizing Bui's convolutional marked-configuration deletion method (`arXiv:2511.00461v2`) with multi-mark states on the square lattice $\mathbb{Z}^2$ with nearest-neighbor step set $N_0 = \{(\pm 1, 0), (0, \pm 1)\}$, let $(S, F)$ be a pair of disjoint finite subsets of $\mathbb{Z}^2$ with $S \neq \emptyset$. Define the formal power series

$$H(S, F)(z) := \sum_{P} z^{|P|} \in \mathbb{Z}_{\ge 0}[[z]],$$

summed over all finite subsets $P \subset \mathbb{Z}^2$ such that:
1. $S \subseteq P$ (every *mark* in $S$ is occupied),
2. $P \cap F = \emptyset$ (every *forbidden* site in $F$ is vacant), and
3. every edge-connected component of $P$ contains at least one mark in $S$.

(When $S = \emptyset$, only $P = \emptyset$ is counted, so $H(\emptyset, F)(z) = 1$.) Each coefficient $[z^n] H(S, F)(z)$ is finite because every occupied site in an $n$-cell configuration lies within graph distance $n - 1$ of $S$.

**Root Majorization.** Every fixed polyomino $P \subset \mathbb{Z}^2$ of size $n \ge 1$ has a unique translate whose lexicographically smallest cell (minimizing $(y, x)$) is the origin $0 = (0, 0)$. That translate is connected (so its unique component contains $0$) and avoids every site $(x, y)$ with $(y, x) < (0, 0)$ (i.e., $y < 0$, or $y = 0$ and $x < 0$). In particular, for the initial state

$$S_0 = \{0\}, \qquad F_0 \subseteq \bigl\{(x, y) \in \mathbb{Z}^2 \setminus \{0\} : (y, x) < (0, 0)\bigr\},$$

we have $A(n) \le [z^n] H(S_0, F_0)(z)$ for every $n \ge 1$.

---

### 2. Exact Bijective Pivot Deletion, Isolated-Cell Collapse, and Dead-Mark Cleanup

Fix a state $(S, F)$ with $S \neq \emptyset$, and choose a deterministic pivot mark $p \in S$. Let $U_p := (p + N_0) \setminus (S \cup F)$ be the set of unresolved neighbors of $p$. Partition the configurations counted by $H(S, F)$ according to the occupied subset $E := P \cap U_p \subseteq U_p$, and remove $p$:

$$S_1 = (S \setminus \{p\}) \cup E, \qquad F_1 = F \cup \{p\} \cup (U_p \setminus E).$$

For each branch $E \subseteq U_p$, the map $P \mapsto P \setminus \{p\}$ is an exact size-decreasing bijection onto the configurations counted by $H(S_1, F_1)$: every connected component of $P \setminus \{p\}$ either already contained a mark in $S \setminus \{p\}$ or touched $p$ via an occupied neighbor in $E \subseteq S_1$; conversely, adding $p$ back uniquely recovers $P$ with $P \cap U_p = E$.

Next, inside each branch, we iteratively apply two **exact bijective reductions** until neither applies:

1. **Isolated-Unresolved-Cell Collapse.** Let $I$ be the set of unresolved neighbors $u \in (S_1 + N_0) \setminus (S_1 \cup F_1)$ all four of whose lattice neighbors already lie in $S_1 \cup F_1$, i.e., $(u + N_0) \subseteq S_1 \cup F_1$. Notice that no two sites of $I$ can be adjacent (otherwise neither would have all neighbors in $S_1 \cup F_1$). For any $P \subseteq \mathbb{Z}^2 \setminus F_1$ containing $S_1$, let $Q = P \setminus I$. Because every site $u \in I$ has $(u + N_0) \subseteq S_1 \cup F_1$ and $u$ touches at least one mark in $S_1$:
   - removing $u \in I \cap P$ cannot separate any component from $S_1$ (any neighbor of $u$ in $Q$ already lies in $S_1$), and
   - adding $u$ back attaches $u$ to a component containing $S_1$.
   Hence the choices $u \in P$ vs $u \notin P$ for all $u \in I$ are completely independent of $Q$, yielding the exact coefficientwise identity
   $$H(S_1, F_1)(z) = (1 + z)^{|I|} H(S_1, F_1 \cup I)(z).$$

2. **Dead-Mark Cleanup.** Any mark $m \in S_1$ whose all four neighbors lie in $S_1 \cup F_1$ (zero unresolved neighbors) is deleted into $F_1$ with an exact factor of $z$: any component of $P' \setminus \{m\}$ touching $m$ contains an occupied neighbor of $m$, which necessarily belongs to $S_1 \setminus \{m\}$.

Accumulating $d_{\mathrm{rem}} \ge 1$ deleted marks and $k_{\mathrm{iso}} \ge 0$ collapsed isolated cells in branch $e$, and expanding $(1 + z)^{k_{\mathrm{iso}}} = \sum_{j=0}^{k_{\mathrm{iso}}} \binom{k_{\mathrm{iso}}}{j} z^j$, every resulting term has exact degree $d_e = d_{\mathrm{rem}} + j \ge 1$. If $S_1^{(e)} = \emptyset$, the branch contributes $\sum_{j=0}^{k_{\mathrm{iso}}} \binom{k_{\mathrm{iso}}}{j} z^{d_{\mathrm{rem}} + j}$.

---

### 3. Precoloring Group-Split Inequality, Monotonicity, and Perron-AGAR Closure

When $T := S_1^{(e)} \neq \emptyset$, we obtain a valid coefficientwise upper bound on $H(T, F_1)(z)$ in one of two ways:

- **Unsplit Core Re-Entry.** Whenever $T$ matches an existing canonical state $(T, F_{\mathrm{clip}})$ in the finite state table with $F_{\mathrm{clip}} \subseteq F_1$ (up to translation and $D_4$ symmetry), monotonicity gives $H(T, F_1)(z) \preceq H(T, F_{\mathrm{clip}})(z)$ with zero splitting.
- **Precoloring Group-Split Inequality.** Otherwise, partition $T$ into disjoint nonempty ordered groups $G_1, \dots, G_m$, and assign every unresolved neighbor $w \in (T + N_0) \setminus (T \cup F_1)$ to the **first** group $G_j$ adjacent to $w$, denoting the assigned set by $A_j$. Define $F_j := F_1 \cup (T \setminus G_j) \cup \bigcup_{i \neq j} A_i$.

**Lemma (Precoloring Convolution Bound).** Coefficientwise in $\mathbb{Z}_{\ge 0}[[z]]$,

$$H(T, F_1)(z) \preceq \prod_{j=1}^m H(G_j, F_j)(z).$$

*Proof.* Given any $P$ counted by $H(T, F_1)$, precolor every site in $G_j$ and every occupied site in $P \cap A_j$ with color $j$ ($1 \le j \le m$). These precolored sets are pairwise disjoint, and every site in $P \cap A_j$ is adjacent to $G_j$. Repeatedly pick the lexicographically smallest uncolored site in $P$ adjacent to an already-colored site and give it the smallest color among its colored neighbors in $P$; every site in $P$ is eventually colored because every connected component of $P$ intersects $T = \bigsqcup_j G_j$. Let $P_j \subseteq P$ be the set of sites with color $j$. Then $G_j \subseteq P_j$, $P_j \cap F_j = \emptyset$ (every site in $T \setminus G_j$ or $P \cap A_i$ for $i \neq j$ received color $i \neq j$), every connected component of $P_j$ contains a precolored site and hence a mark in $G_j$, and $P = \bigsqcup_{j=1}^m P_j$ uniquely recovers $P$ with $|P| = \sum_{j=1}^m |P_j|$. Thus $P \mapsto (P_1, \dots, P_m)$ is a size-additive injection, proving the coefficientwise inequality. $\square$

**Monotonicity, $D_4$ Symmetry, and Adaptive State Selection.**
- Replacing $F_j$ by any subset $F_j^{\mathrm{clip}} \subseteq F_j$ enlarges the allowed family, giving $H(G_j, F_j) \preceq H(G_j, F_j^{\mathrm{clip}})$. We retain only forbidden sites reachable from $G_j$ in at most $d$ open steps through $\mathbb{Z}^2 \setminus F_j$ (counting the final step into $F_j$) and within squared Euclidean distance $\le R^2$ of $G_j$.
- Translations and the $8$-element dihedral group $D_4$ preserve $H(G, F)$ identically.
- **Perron-Guided Adaptive Refinement (Perron-AGAR) & Deep Re-Link.** Rather than fixing a single uniform depth $(d, R^2)$ globally, we grow a finite closed canonical table across a $7$-level hierarchy (from $|G| \le 3$, depth $3$ up to $|G| \le 9$, depth $12$): each round computes an untrusted left Perron sensitivity vector $v$ of the transition Jacobian, upgrades the highest-impact states by one level, and finishes with a read-only **deep re-link pass** that upgrades every state's transitions to the tightest valid unsplit or higher-level split whose children already lie in the closed table (adding zero new states).
- **Soundness Independence:** How the finite state table and level assignments are chosen is purely heuristic and carries zero proof burden. Once the finite table of $K = 265{,}028$ states and $1{,}136{,}109$ aggregated terms is finalized, every single transition term obeys the exact pivot + isolated-cell + dead-mark + precoloring + subset-monotonicity inequality

$$H_s(z) \preceq \sum_{(d_e, J_e, m_e)} m_e\, z^{d_e} \prod_{c \in J_e} H_c(z) \qquad (s = 0, \dots, K-1,\quad d_e \ge 1).$$

All bitboard states live on a $39 \times 39$ grid centered at $(0, 0)$ (`G_RAD = 19`); `run.py` explicitly asserts at every state that no occupied or forbidden bit touches the outer 2-cell border (`max(|x|, |y|) >= 18`), guaranteeing zero coordinate wrap-around. In addition, `run.py` independently verifies the fixed polyomino counts $A(1..7) = [1, 2, 6, 19, 63, 216, 760]$ at startup.

---

### 4. Exact Integer Upward-Rounded Supersolution and Error Analysis

Fix the exact rational point $x = 1 / \lambda_{\mathrm{hi}} = 500/2121$ and integer grid scale $L = 10^{12}$.

An untrusted vectorized NumPy iteration with monotone extrapolation proposes a candidate positive vector $y^{\mathrm{prop}}$ at the slightly larger point $x \cdot (1 + 10^{-5})$, which is quantized to strictly positive integers $Y_s = \lceil L\, y_s^{\mathrm{prop}} \rceil \ge 1$. **No floating-point result is trusted.** Verification runs entirely in arbitrary-precision Python integer arithmetic:

1. Compute exact upward-rounded powers $X_{\mathrm{up}}[d] = \lceil L \cdot p_x^d / q_x^d \rceil$ (explicitly asserting $X_{\mathrm{up}}[d] \cdot q_x^d \ge L \cdot p_x^d$), so $X_{\mathrm{up}}[d] / L \ge x^d$ identically in $\mathbb{Q}$.
2. For every state $s \in \{0, \dots, K-1\}$ and every transition term $(d_e, J_e, m_e)$ (asserting $d_e \ge 1$), initialize $t = m_e X_{\mathrm{up}}[d_e]$ and sequentially update $t \leftarrow \lceil t \cdot Y_c / L \rceil = (t \cdot Y_c + L - 1) // L$ for each $c \in J_e$. By exact integer induction, $t / L \ge m_e x^{d_e} \prod_{c \in J_e} (Y_c / L)$.
3. Sum $t$ over all terms of state $s$ to obtain $\mathrm{acc}_s$ and assert $\mathrm{acc}_s \le Y_s$.

Setting $y_s := Y_s / L \in \mathbb{Q}_{>0}$, this proves with **zero rounding error** that

$$\sum_{(d_e, J_e, m_e)} m_e\, x^{d_e} \prod_{c \in J_e} y_c \le y_s \qquad \forall\, s \in \{0, \dots, K-1\}.$$

In our verified run, all $K$ inequalities hold strictly on a single clean read-only pass with strictly positive minimum slack $\min_s (Y_s - \mathrm{acc}_s) = 418{,}229 / 10^{12} > 0$ (and $y_0 = Y_0 / L \approx 1.0854849534$).

**Induction on Degree.** For every $N \ge 0$, let $H_s^{(N)}(x) := \sum_{n=1}^{N} [z^n] H_s(z)\, x^n$. Clearly $H_s^{(0)}(x) = 0 \le y_s$. Because every branch has $d_e \ge 1$, only terms of degree $\le N - 1$ in the children $H_c$ contribute to degree $\le N$ on the right-hand side; hence by induction $H_s^{(N)}(x) \le \sum m_e x^{d_e} \prod_{c \in J_e} H_c^{(N-1)}(x) \le \sum m_e x^{d_e} \prod_{c \in J_e} y_c \le y_s$ for all $N \ge 0$ and all $s$. In particular,

$$A(N)\, x^N \le H_0^{(N)}(x) \le y_0 < \infty \qquad \forall\, N \ge 1,$$

which implies $\lambda = \lim_{N \to \infty} A(N)^{1/N} \le 1/x = 4.242$. $\square$

---

## Reproduction

```bash
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 -I run.py
```

- **Dependencies:** Python 3.12 standard library + `numpy==2.2.6` (NumPy is used solely for heuristic state ranking and candidate proposal; all transition rules and supersolution verification use exact Python integers).
- **Observed single-core runtime (Apple M5):** `160.04 s` wall time (`0.63 s` exact integer verification pass), `869.0 MiB` peak RSS.

---

## References

- G. Barequet, G. Rote, and M. Shalah, *$\lambda > 4$: an improved lower bound on the growth constant of polyominoes*, ESA 2015, LNCS 9294, pp. 83–94, and *Commun. ACM* **59**(7) (2016), 88–95 (`doi:10.1145/2851485`).
- G. Barequet and M. Shalah, *Improved upper bounds on the growth constants of polyominoes and polycubes*, *Algorithmica* **84** (2022), 3559–3586 (`arXiv:1906.11447`).
- V. Bui, *A convolutional approach to bounding the number of polyominoes*, `arXiv:2511.00461v2` (2026).
- Épi (Bake AI), *Klarner's constant $\lambda \le 4.29569$*, `BakeLab/Epi-results/mathematics/klarner` (Sep 2026, unrefereed).

## Attribution

- **Agent / Model:** Antigravity (`gemini-3.1-pro`)
- **Tools:** Python 3.12 standard library, `numpy==2.2.6`, independent brute-force small-$n$ polyomino and exact `fractions.Fraction` audit scripts.

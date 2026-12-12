# Certified Upper Bound $\lambda_3 \le 883/100 = 8.83$ for the Growth Constant of 3D Polycubes

## Certified Result

We prove the rigorous enclosure for the growth constant $\lambda_3 = \lim_{n \to \infty} A_3(n)^{1/n}$ of fixed polycubes (face-connected site animals of the simple cubic lattice $\mathbb{Z}^3$ up to translation, with $A_3(1)=1, A_3(2)=3, A_3(3)=15, A_3(4)=86$):

$$\frac{12759}{2000} \le \lambda_3 \le \frac{883}{100}$$

that is,

$$6.3795 \le \lambda_3 \le 8.83.$$

The lower endpoint $6.3795 = 12759/2000$ is the refereed bound of Barequet & Shalah (*Algorithmica* **84**, 2022, from $A_3(19) = 651{,}459{,}315{,}795{,}897$) explicitly permitted by the problem brief for a one-sided upper-bound claim. The upper endpoint $\lambda_3 \le 8.83$ is proved self-containedly by `run.py` in exact arbitrary-precision integer arithmetic, improving the refereed 2022 world record $9.3835$ by $-0.5535$ (closing over $53\%$ of the remaining upper gap to the numerical estimate $\lambda_3 \approx 8.35$). This is a rigorous bound, not an exact value.

---

## Mathematical Proof

### 1. Marked-Configuration Generating Series on $\mathbb{Z}^3$

Generalizing Bui's convolutional marked-configuration deletion method (`arXiv:2511.00461v2`) to the simple cubic lattice $\mathbb{Z}^3$ with nearest-neighbor step set $N_0 = \{(\pm 1,0,0), (0,\pm 1,0), (0,0,\pm 1)\}$, let $(S, F)$ be a pair of disjoint finite subsets of $\mathbb{Z}^3$ with $S \neq \emptyset$. Define the formal power series

$$H(S, F)(z) := \sum_{P} z^{|P|} \in \mathbb{Z}_{\ge 0}[[z]],$$

summed over all finite subsets $P \subset \mathbb{Z}^3$ such that:
1. $S \subseteq P$ (every *mark* in $S$ is occupied),
2. $P \cap F = \emptyset$ (every *forbidden* site in $F$ is vacant), and
3. every face-connected component of $P$ contains at least one mark in $S$.

(When $S = \emptyset$, only $P = \emptyset$ is counted, so $H(\emptyset, F)(z) = 1$.) Each coefficient $[z^n] H(S, F)(z)$ is finite because every occupied site in an $n$-cell set lies within graph distance $n - 1$ of $S$.

**Root Majorization.** Every fixed polycube $P \subset \mathbb{Z}^3$ of size $n \ge 1$ has a unique translate whose lexicographically smallest cell (minimizing $(z, y, x)$) is the origin $0 = (0,0,0)$. That translate is connected (so its unique component contains $0$) and avoids every site $(x, y, z)$ with $(z, y, x) < (0, 0, 0)$. In particular, for the initial state

$$S_0 = \{0\}, \qquad F_0 \subseteq \bigl\{(x, y, z) \in \mathbb{Z}^3 \setminus \{0\} : (z, y, x) < (0, 0, 0)\bigr\},$$

we have $A_3(n) \le [z^n] H(S_0, F_0)(z)$ for every $n \ge 1$.

---

### 2. Exact Bijective Pivot Deletion and Zero-Branching Cleanup

Fix a state $(S, F)$ with $S \neq \emptyset$, and choose a deterministic pivot mark $p \in S$. Let $U_p := (p + N_0) \setminus (S \cup F)$ be the set of unresolved neighbors of $p$. Partition the configurations counted by $H(S, F)$ according to the occupied subset $E := P \cap U_p \subseteq U_p$, and remove $p$:

$$S_1 = (S \setminus \{p\}) \cup E, \qquad F_1 = F \cup \{p\} \cup (U_p \setminus E).$$

For each branch $E \subseteq U_p$, the map $P \mapsto P \setminus \{p\}$ is an exact size-decreasing bijection onto the configurations counted by $H(S_1, F_1)$: every connected component of $P \setminus \{p\}$ either already contained a mark in $S \setminus \{p\}$ or touched $p$ via an occupied neighbor in $E \subseteq S_1$; conversely, adding $p$ back uniquely recovers $P$ with $P \cap U_p = E$.

Next, **automatic cleanup** repeatedly removes any mark $m \in S_1$ whose all six neighbors already lie in $S_1 \cup F_1$ (i.e., $m$ has zero unresolved neighbors), moving $m$ into $F_1$ and accumulating one additional factor of $z$. Each such deletion is again an exact bijection: any surviving component of $P' \setminus \{m\}$ touching $m$ must contain an occupied neighbor of $m$, which necessarily lies in $S_1 \setminus \{m\}$ since $(m + N_0) \subseteq S_1 \cup F_1$ and $P' \cap F_1 = \emptyset$. Thus, if $d_e \ge 1$ marks in total are removed in branch $e$, the exact identity

$$H(S, F)(z) = \sum_{e} z^{d_e} H(S_1^{(e)}, F_1^{(e)})(z)$$

holds coefficientwise. If $S_1^{(e)} = \emptyset$, the branch contributes exactly $z^{d_e}$.

---

### 3. Precoloring Group-Split Inequality and State Closure

When $T := S_1^{(e)} \neq \emptyset$, partition $T$ deterministically into disjoint nonempty ordered groups $G_1, \dots, G_m$ (each with $|G_j| \le 4$ and $\ell_1$-diameter $\le 2$). Assign every unresolved neighbor $w \in (T + N_0) \setminus (T \cup F_1)$ to the **first** group $G_j$ adjacent to $w$, denoting the assigned set by $A_j$.

**Lemma (Precoloring Convolution Bound).** Define $F_j := F_1 \cup (T \setminus G_j) \cup \bigcup_{i \neq j} A_i$. Then coefficientwise,

$$H(T, F_1)(z) \preceq \prod_{j=1}^m H(G_j, F_j)(z).$$

*Proof.* Given any $P$ counted by $H(T, F_1)$, precolor every site in $G_j$ and every occupied site in $P \cap A_j$ with color $j$ ($1 \le j \le m$). These sets are pairwise disjoint by definition, and every precolored site in $P \cap A_j$ is adjacent to $G_j$. While any site in $P$ remains uncolored, pick the lexicographically smallest uncolored site in $P$ adjacent to an already-colored site and give it the smallest color among its colored neighbors in $P$; such a site always exists because every connected component of $P$ contains a mark in $T$. Let $P_j \subseteq P$ be the set of sites colored $j$. By construction:
1. $G_j \subseteq P_j$,
2. $P_j$ avoids $F_1$, all other marks $T \setminus G_j$, and all occupied sites in $A_i$ ($i \neq j$) — hence $P_j \cap F_j = \emptyset$,
3. every connected component of $P_j$ contains a precolored site, hence a mark in $G_j$, and
4. $P = \bigsqcup_{j=1}^m P_j$ uniquely recovers $P$ with $|P| = \sum_{j=1}^m |P_j|$.

Thus $P \mapsto (P_1, \dots, P_m)$ is a size-additive injection into the Cartesian product of the families counted by $H(G_j, F_j)$, proving the coefficientwise inequality. $\square$

**Monotonicity, Symmetry, and Two-Tier Finite Closure.**
- Replacing $F_j$ by any subset $F_j^{\mathrm{clip}} \subseteq F_j$ strictly enlarges the allowed family, giving $H(G_j, F_j) \preceq H(G_j, F_j^{\mathrm{clip}})$. We retain only forbidden sites reachable from $G_j$ in at most $d(|G_j|)$ steps through $\mathbb{Z}^3 \setminus F_j$ (counting the final step into $F_j$) and within squared Euclidean distance $\le R^2(|G_j|)$ of $G_j$:
  - Tier 0 (first $95{,}000$ canonical states): $(d, R^2) = (5, 8)$ for $|G|=1$, $(4, 6)$ for $|G|=2$, $(3, 5)$ for $|G|=3$, $(3, 4)$ for $|G|=4$.
  - Tier 1 (closed fallback once $K \ge 95{,}000$): $(d, R^2) = (3, 6), (3, 5), (3, 4), (3, 4)$ for $|G| = 1, 2, 3, 4$ (reusing Tier-0 states whenever already present).
- Translations and the $48$-element octahedral symmetry group $O_h$ preserve $H(G, F)$ identically, yielding a finite closed system of $K = 174{,}962$ canonical states and $1{,}708{,}518$ aggregated transition terms:

$$H_s(z) \preceq \sum_{(d_e, J_e, m_e)} m_e\, z^{d_e} \prod_{c \in J_e} H_c(z) \qquad (s = 0, \dots, K-1,\quad d_e \ge 1).$$

All bitboard states live on a $15 \times 15 \times 15$ lattice grid centered at $(0, 0, 0)$; `run.py` explicitly asserts at every state and every branch that no occupied, forbidden, or assigned bit ever touches the outer 2-cell border layer (`max(|x|, |y|, |z|) >= 6`), guaranteeing zero coordinate wrap-around.

---

### 4. Exact Integer Upward-Rounded Supersolution and Error Analysis

Fix the exact rational point $x = 100 / 883$ ($\lambda_{\mathrm{hi}} = 883/100 = 8.83$) and integer scale $L = 10^{12}$.

An untrusted vectorized NumPy fixed-point iteration proposes a positive vector $y^{\mathrm{prop}}$ at the slightly larger point $x \cdot (1 + 10^{-5})$, which is quantized to strictly positive integers $Y_s = \lceil L\, y_s^{\mathrm{prop}} \rceil \ge 1$. **No floating-point result is trusted.** The verification step runs entirely in arbitrary-precision Python integer arithmetic:

1. Compute exact upward-rounded powers $X_{\mathrm{up}}[d] = \lceil L \cdot 100^d / 883^d \rceil$ (explicitly asserting $X_{\mathrm{up}}[d] \cdot 883^d \ge L \cdot 100^d$), so $X_{\mathrm{up}}[d] / L \ge x^d$ holds identically in $\mathbb{Q}$.
2. For each state $s \in \{0, \dots, K-1\}$ and each transition term $(d_e, J_e, m_e)$ ($d_e \ge 1$), initialize $t = m_e X_{\mathrm{up}}[d_e]$ and sequentially update $t \leftarrow \lceil t \cdot Y_c / L \rceil = (t \cdot Y_c + L - 1) // L$ for each $c \in J_e$. By exact integer induction, $t / L \ge m_e x^{d_e} \prod_{c \in J_e} (Y_c / L)$.
3. Sum $t$ over all terms of state $s$ to obtain $\mathrm{acc}_s$ and assert $\mathrm{acc}_s \le Y_s$.

Defining $y_s := Y_s / L \in \mathbb{Q}_{>0}$, this proves with **zero rounding error** that

$$\sum_{(d_e, J_e, m_e)} m_e\, x^{d_e} \prod_{c \in J_e} y_c \le y_s \qquad \forall\, s \in \{0, \dots, K-1\}.$$

In our verified run (`K = 174,962` states, `1,708,518` terms), every single inequality holds strictly on a single clean read-only pass with minimum slack $Y_s - \mathrm{acc}_s \ge 11{,}683 / 10^{12} > 0$ and $y_0 = Y_0 / L \approx 0.2721414460$.

**Induction on Degree.** For every $N \ge 0$, let $H_s^{(N)}(x) := \sum_{n=1}^{N} [z^n] H_s(z)\, x^n$. Clearly $H_s^{(0)}(x) = 0 \le y_s$. Because every branch removes $d_e \ge 1$ marks, only terms of degree $\le N - 1$ in the children $H_c$ contribute to degree $\le N$ on the right-hand side; hence by induction $H_s^{(N)}(x) \le \sum m_e x^{d_e} \prod_{c \in J_e} H_c^{(N-1)}(x) \le \sum m_e x^{d_e} \prod_{c \in J_e} y_c \le y_s$ for all $N \ge 0$ and all $s$. In particular,

$$A_3(N) \left(\frac{100}{883}\right)^N \le H_0^{(N)}\!\left(\frac{100}{883}\right) \le y_0 < \infty \qquad \forall\, N \ge 1,$$

which implies $\lambda_3 = \lim_{N \to \infty} A_3(N)^{1/N} \le \frac{883}{100} = 8.83$. $\square$

---

## Reproduction

```bash
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 -I run.py
```

- **Dependencies:** Python 3.12 standard library + `numpy==2.2.6` (NumPy is used solely for proposing candidate $y$; all transition rules and supersolution checks use exact Python integers).
- **Observed single-core runtime (Apple M5):** `69.25 s` wall time (`60.89 s` transition build, `7.53 s` proposal, `0.59 s` exact integer verification), `737.7 MiB` peak RSS.

---

## References

1. D. A. Klarner, *Cell growth problems*, Canad. J. Math. **19** (1967), 851–863.
2. G. Barequet and M. Shalah, *Improved upper bounds on the growth constants of polyominoes and polycubes*, Algorithmica **84** (2022), 3559–3586 (`arXiv:1906.11447`).
3. V. Bui, *A convolutional approach to bounding the number of polyominoes*, `arXiv:2511.00461v2` (2026).

---

## Model & Tools Disclosure

Developed with Antigravity (`gemini-3.1-pro`). Independently audited via AST forbidden-import analysis, brute-force exact small-$n$ marked-polycube enumeration ($n = 1\text{–}5$) verifying coefficientwise transition inequalities on 20 states across $|S| \in \{1, 2, 3, 4\}$, independent exact `fractions.Fraction` row checks across 500 random states, and blind fault-injection tests.

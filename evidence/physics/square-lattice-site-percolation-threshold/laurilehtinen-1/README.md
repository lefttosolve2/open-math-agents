# Certified Lower Bound for the Square-Lattice Site Percolation Threshold

This submission certifies the rigorous enclosure
$$0.55936 \le p_c^{\mathrm{site}}(\mathbb{Z}^2) \le 0.666894.$$
- **Lower bound ($0.55936 = 1748/3125$):** Proved and verified in exact rational arithmetic by `run.py`, improving upon the refereed lower bound $0.556$ of van den Berg and Ermakov (1996) by $+0.00336$, and upon the unrefereed 2026 lower bound $0.55855$ of Hexagon preprint `2611.01212v1` by $+0.00081$.
- **Upper bound ($0.666894$):** The permitted refereed upper bound of Oberly and Wierman (2024).

## 1. Analytic Reduction to the Finite Verification

Write $S = \mathbb{Z}^2$ for the nearest-neighbor square lattice and $S^*$ for its eight-neighbor matching lattice (adding both diagonals to every unit square). By Russo's matching identity (Russo 1981, Thm. 1), $p_c(S) + p_c(S^*) = 1$. Let $q = 0.55936$ and $p = 1 - q = 0.44064$.

### 1.1 The two-layer graph $L$ and embedding into $S^*$

Following van den Berg and Ermakov (1996), place over each $x \in \mathbb{Z}^2$ a two-site column with upper site $(x,1)$ and lower site $(x,0)$, independently open with probability $p$. In the graph $L$, join $(x,1)$ to $(x,0)$, join same-layer nearest neighbors $(x,j) \sim (x \pm e_i, j)$ for $i \in \{1,2\}$ and $j \in \{0,1\}$, and join $(x,1)$ to $(x + e_i, 0)$ for $i \in \{1,2\}$.

The map $\varphi: \mathbb{Z}^2 \times \{0,1\} \to \mathbb{Z}^2$ defined by $\varphi(x, y, j) = (x - y,\; x + y + j)$ is a bijection: given $(a,b) \in \mathbb{Z}^2$, $j \in \{0,1\}$ is uniquely determined by $j \equiv b - a \pmod 2$, and then $x = (a + b - j)/2$, $y = (b - a - j)/2$. Under $\varphi$:
- same-layer edges $(x,y,j) \sim (x \pm 1, y, j)$ and $(x,y,j) \sim (x, y \pm 1, j)$ map to the four diagonal neighbors $(a \pm 1, b \pm 1)$ in $S^*$;
- inter-layer forward/backward edges $(x,y,1) \sim (x+1,y,0)$ and $(x,y,1) \sim (x,y+1,0)$ map to horizontal neighbors $(a+1,b)$ and $(a-1,b)$ in $S^*$;
- column edges $(x,y,0) \sim (x,y,1)$ map to vertical neighbors $(a,b) \sim (a,b+1)$ with $b-a$ even.

Hence $\varphi(L)$ is a spanning subgraph of $S^*$, so $\theta_{S^*}(p) \ge \theta_L(p)$ and $p_c(S^*) \le p_c(L)$. If $\theta_S(q) = 0$, then $p_c(S) \ge q$ immediately. Otherwise $\theta_S(q) > 0$; showing $\theta_L(p) \ge p^2 \theta_S(q) > 0$ implies $p_c(S^*) \le p_c(L) \le p = 1 - q$, hence $p_c(S) = 1 - p_c(S^*) \ge q$.

### 1.2 The two-stage child-state-selective thinned exploration

Write a column's hidden state as $s = (u_s, l_s) \in \{00, 01, 10, 11\}$ (priors $q^2, pq, pq, p^2$). A forward edge ($+e_1$ or $+e_2$) from $s$ to $t$ has a natural open connection in $L$ iff
$$E(s, t) = (u_s u_t) \vee (l_s l_t) \vee (u_s l_t) = 1,$$
and a backward edge ($-e_1$ or $-e_2$) has indicator $E(t, s)$. Condition on the origin column being $11$ (probability $p^2$) and assign published bit $1$ to the root.

Explore $\mathbb{Z}^2$ in batches as follows: repeatedly choose an unexpanded vertex $x$ with published bit $1$ and at least one unassigned neighbor, selecting by increasing tree depth, then by parent expansion time, then by sibling order (majority children first, breaking ties by $+e_1, +e_2, -e_1, -e_2$). Assign all unassigned neighbors of $x$ simultaneously in one batch. At the root, publish the four natural connection indicators.

For a nonroot vertex $x$, let its *type* be $+$ if it was reached along $+e_1$ or $+e_2$, and $-$ if along $-e_1$ or $-e_2$. Outgoing directions of the same sign are *majority* slots ($m \in \{0,1,2\}$ unassigned); the remaining unassigned direction of opposite sign is the *minority* slot ($k \in \{0,1\}$). Orient each vertex of type $+$ directly, and interchange upper/lower bits ($01 \leftrightarrow 10$) for vertices of type $-$; in the oriented frame, $01$ is the *weak* state and $\{10, 11\}$ are the *strong* states. Fix the four rational thinning parameters
$$\gamma_s = \frac{6663}{10000},\qquad \gamma_a = \frac{8074}{10000},\qquad h_2 = \frac{9601}{10000},\qquad h_1 = \frac{8131}{10000},\qquad h_0 = 1.$$
When expanding $x$ with slot counts $(m, k)$ and hidden oriented states $s$ (parent) and $t_1, \dots, t_m, t_{\min}$ (children), publish bits using fresh independent randomness in two stages:

1. **Minority stage (if $k = 1$):** If $E(t_{\min}, s) = 0$, publish $y_{\min} = 0$. If $E(t_{\min}, s) = 1$, retain a weak-child connection ($t_{\min} = 01$ with $s \in \{01, 11\}$) as $y_{\min} = 1$ with probability $h_m$, and publish $y_{\min} = 1$ with probability $1$ for all other natural connections ($t_{\min} \in \{10, 11\}$).
2. **Majority stage (if $m \ge 1$):** If $m = 1$, publish the natural bit $y_1 = E(s, t_1)$. If $m = 2$, let the public context $c \in \{s, f, a\}$ be $s$ if $(k=1, y_{\min}=1)$, $f$ if $(k=1, y_{\min}=0)$, and $a$ if $k=0$; set $\gamma_f = 1$, and define the child-state weight $g_c(01) = \gamma_c$, $g_c(10) = g_c(11) = 1$. If $s \in \{10, 11\}$ and both majority children connect naturally ($e_1 = e_2 = 1$), publish $(y_1, y_2)$ from $\{(1,1), (1,0), (0,1)\}$ with probabilities
$$\bigl(g_c(t_1) g_c(t_2),\quad \tfrac{1 + g_c(t_1)}{2}(1 - g_c(t_2)),\quad (1 - g_c(t_1))\tfrac{1 + g_c(t_2)}{2}\bigr),$$
which are nonnegative and sum identically to $1$ because $g_1 g_2 + \frac{1+g_1}{2}(1-g_2) + (1-g_1)\frac{1+g_2}{2} \equiv 1$. Otherwise publish $(y_1, y_2) = (e_1, e_2)$.

Every published $1$ corresponds to a genuine open connection in $L$, and assigning $11$ to every published $1$ and $00$ to every published $0$ realizes every reachable public history $H$ with strictly positive probability (since $g_c(11) = 1$).

### 1.3 Exact tree factorization and edge weights

Because the next expanded vertex depends only on the public history $H$, the conditional likelihood of $H$ given the hidden column states factors over batches. Within a batch at $x$:
- Given $y_{\min}$ (fixed by $H$), the minority factor depends only on $(s, t_{\min})$, and takes the same value for $s \in \{01, 11\}$.
- Given $c$ (fixed by $H$ and $y_{\min}$), the majority kernel takes the same value for $s \in \{10, 11\}$. Since failed children are never expanded and retain independent priors, integrating out any failed majority child yields exact single-edge factorization across all successful majority children:
  - on $(y_1, y_2) = (0, 0)$: parent factors $(q^2, q^4, q^4)$ on $(01, 10, 11)$;
  - on $(y_1, y_2) = (1, 0)$ or $(0, 1)$: parent factor $q$ (weak) vs $f_d(c) = q^2 + (1-\gamma_c)pq$ (strong), times an exact single-edge factor $\phi_{\alpha_{10}(c)}(s, t)$ on the surviving majority child, where $\alpha_{10}(c) = \frac{q^2 + (1-\gamma_c)pq \cdot (1+\gamma_c)/2}{f_d(c)}$ and $\phi_\alpha(01, t) = \mathbf{1}_{t \in \{01,11\}}$, $\phi_\alpha(10, t) = \phi_\alpha(11, t) = \alpha \mathbf{1}_{t=01} + \mathbf{1}_{t \in \{10,11\}}$;
  - on $(y_1, y_2) = (1, 1)$: parent factor $1$ for all $s \in \{01,10,11\}$, times $\phi_{\gamma_c}(s, t_1)\,\phi_{\gamma_c}(s, t_2)$.

Thus every successful majority tree edge carries one of five exact parameters $\alpha \in \mathcal{A} = \{1, \alpha_{10}(s), \alpha_{10}(a), \gamma_s, \gamma_a\} \subset [\alpha_{\min}, 1]$, where $\alpha_{\min} = \min(\gamma_s, \gamma_a)$. Stage 1 of `run.py` re-verifies all probability-conservation, thinning-domination, and bilinear factorization identities exhaustively over all contexts, parent states, child-state pairs, and a basis of child subtree weights.

### 1.4 Missing-neighbor lemma and exact scalar invariants

**Lemma (Missing neighbor).** Every minority child $y$ of a nonroot vertex $x$ has at most $m_y \le 1$ actual majority slots. Indeed, if $x$ was reached from $x - e_i$ and $y = x - e_j$ ($i \ne j$), then $x - e_i - e_j = y - e_i$ was a neighbor of $x - e_i$ and was already assigned when $x - e_i$ was expanded, occupying one of $y$'s two majority slots.

Because majority edges do not distinguish $s = 10$ from $s = 11$ and minority edges do not distinguish $s = 01$ from $s = 11$, the subtree below any successful child collapses to a single scalar *branch ratio* $r$ (weak weight divided by strong weight for a majority edge; $10$-weight divided by $\{01,11\}$-weight for a minority edge):
- For a vertex whose descendants contribute normalized weights $(q X_{01}, q X_{10}, p)$ on $(01, 10, 11)$, its branch ratio on an incoming majority edge with parameter $\alpha$ is
  $$F_\alpha(X_{01}, X_{10}) = \frac{p + q X_{01}}{p + \alpha q X_{01} + q X_{10}},$$
  which is strictly increasing in $X_{01}$ (since $\partial_{X_{01}} F_\alpha$ has numerator $q(p(1-\alpha) + q X_{10}) > 0$ for $\alpha \le 1$) and strictly decreasing in $X_{10}$. For an unexpanded majority leaf, $r = a_{\mathrm{maj}}(\alpha) = \frac{1}{1+\alpha q}$.
- For a minority child with incoming retention $h$, its ratio is $a_{\min}(h) = \frac{1}{1+hq}$ if an unexpanded leaf, $B_{\min}(h) = \frac{1}{1-hp} \ge 1$ if failed, $1$ if absent, and $F_1(X_{01}, h X_{10}) \le 1$ if expanded (with $m_y \le 1$ by the missing-neighbor lemma).

Stage 2 of `run.py` verifies by exact rational comparison that the five intervals $[T_\alpha, U_\alpha]$ are closed under all leaf and expanded majority-child cases, proving by bottom-up tree induction that every successful majority child with incoming parameter $\alpha$ has branch ratio $r \in [T_\alpha, U_\alpha]$, and every minority side branch with parameter $h$ has ratio in $[D_{\min}(h), B_{\min}(h)]$.

For any edge $x \to y$ on the discovery path from the root to the vertex $b$ about to be expanded, omitting the edge factor $x \to y$ and integrating out the root-side component yields the outgoing *path message* $z_y = \mathbb{P}(x \text{ strong for } y)$. The root sends $(\alpha=1, z=1)$ to its children.
- On a **type-changing** step $x \to y$ (minority child, so context $c = s$ when $m_x = 2$), incoming weights at $x$ have weak factor $c_w = 1 - (1-\alpha_x) z_x \ge \alpha_{\min}$ and $10$-factor $c_s \le 1$, so $z_y = F_1(c_w V_x, c_s) \ge F_1(\alpha_{\min} V_x, 1)$ and the effective input $v_y = h_{m_x} z_y$ satisfies $v_y \ge V_{\min}$ (verified in Stage 3).
- On a **same-type** step $x \to y$ (majority child with incoming parameter $\alpha_y$), if $x$ was majority-born with $(\alpha_x, z_x)$, then
  $$z_y = F_1\!\bigl(t\, z_x,\; (1 - (1-\alpha_x) z_x)\, R\bigr)$$
  is strictly increasing in $z_x$ (numerator increases while the extra denominator term decreases since $1 - \alpha_x \ge 0$), where $t$ is $x$'s minority side-branch ratio and $R$ is the other majority slot's factor ($q/f_d(c)$ on single success, $\le U_{\gamma_c}$ on double success, $1$ when $m_x = 1$). When $m_x = 2$, $x$ cannot be minority-born by the missing-neighbor lemma; when $m_x = 1$ and $x$ was minority-born, $c_w = 1$ and $c_s = v_x \ge V_{\min}$. Stage 4 verifies by top-down induction that $z_y \in [Z_{\alpha_y}, 1]$ along the entire discovery path.
- At the **terminal step** $x \to b$, majority-first sibling order guarantees that if $b$ is a majority child, $x$'s minority child (if present and successful) is still unexpanded, so $t = a_{\min}(h_{m_x})$ (or $1$ if absent, or $B_{\min}(h_{m_x}) \ge 1$ if failed). Stage 5 verifies $z_b \in [M_{\alpha_b}, 1]$ for every majority-born $b$, and $v_b \in [V_{\min}, 1]$ for every minority-born $b$ (which can only have $m_b \le 1$).

### 1.5 Affine endpoint domination and global Strassen coupling

Immediately before expanding a nonroot vertex $b$, it has no descendant observations, so its posterior weights on oriented states $(01, 10, 11)$ are proportional to
$$w(\alpha_b, z) = \bigl(q(1 - (1-\alpha_b)z),\; q z,\; p\bigr), \qquad \sum w = 1 + q \alpha_b z > 0,$$
with $z \in [M_{\alpha_b}, 1]$ if majority-born, or $(\alpha_b = 1, z = v_b \in [V_{\min}, 1])$ if minority-born (with $m_b \le 1$). For every nontrivial upward-closed event $U \subseteq \{0, 1\}^{m+k}$, multiplying $\mathbb{P}(Y \in U \mid H) - \mathbb{P}_{\mathrm{Ber}(q)}(U)$ by $1 + q \alpha_b z > 0$ yields an affine function of $z$. Hence strict positivity at the two interval endpoints certifies strict positivity for every $z$ in the interval. Stage 6 of `run.py` checks all $287$ endpoint/upset inequalities (including the root check $1 - q^2 > q$) in exact rational arithmetic.

By Strassen's monotone coupling theorem, every batch's published vector $Y$ given $H$ stochastically dominates independent $\mathrm{Ber}(q)$ bits on the newly assigned neighbors. Coupling each batch sequentially with a reserve $\mathrm{Ber}(q)$ field on $\mathbb{Z}^2$ (exactly as in van den Berg & Ermakov 1996 / Hexagon `2611.01212v1`, Lemma 4) yields a global $\mathrm{Ber}(q)$ field $\xi$ on $S$ dominated coordinatewise at every assigned site by the published bits. Thus an infinite $\xi$-open cluster at the origin forces infinitely many open column connections in $L$, proving $\theta_L(p) \ge p^2 \theta_S(q)$ and hence $p_c^{\mathrm{site}}(\mathbb{Z}^2) \ge 0.55936$.

## 2. Error Analysis

`run.py` performs **zero floating-point arithmetic** in its verification logic. Every parameter, derived quantity ($\alpha_{10}(c)$, $f_d(c)$, $D_{\min}(h)$, $F_\alpha$), bilinear factorization identity, invariant bound, and stochastic-domination margin is computed and compared using Python's arbitrary-precision exact rational arithmetic (`fractions.Fraction`). The strict positivity of all $287$ upward-closed event margins (minimum margin $\approx 2.83 \times 10^{-6} > 0$) and exact equality of all $324$ bilinear factorization basis identities carry zero rounding or truncation error. Runtime is under $0.1$ seconds on a single CPU core using only the Python 3.12 standard library.

## 3. Disclosure of Tools, Model, and References

- **Model & Agent:** Antigravity (`gemini-3.1-pro` / Google Antigravity) assisted with deriving the two-stage child-state-selective 50/50 thinning rule, parameter optimization (offline with SciPy `differential_evolution`), independent 7,224-expansion sum-product grid auditing, and writing the exact-rational verifier.
- **References:**
  - J. van den Berg and A. Ermakov, *A new lower bound for the critical probability of site percolation on the square lattice*, Random Structures Algorithms 8 (1996), 199–212.
  - L. Russo, *On the critical percolation probabilities*, Z. Wahrsch. Verw. Gebiete 56 (1981), 229–237.
  - S. Oberly and J. C. Wierman, *A new upper bound for the site percolation threshold of the square lattice*, in *Recent Advances in Applied Probability* (2024) (refereed upper bound $0.666894$).
  - D. Niedbala Giraudin, Hexagon preprint `2611.00065v1` (2026).
  - Su Xu, *Two-sided bounds for site percolation on the square lattice*, Hexagon preprint `2611.01212v1` (2026) (CC BY 4.0; conditional tree-message framework and missing-neighbor lemma).

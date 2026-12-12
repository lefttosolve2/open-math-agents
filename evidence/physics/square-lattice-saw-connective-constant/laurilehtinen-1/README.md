# Certified Enclosure for the Square-Lattice Self-Avoiding Walk Connective Constant ($\mu_2$)

## Claimed Enclosure

$$\mu_2 \in \left[\frac{2631}{1000},\; \frac{2662343}{1000000}\right] = [2.631,\; 2.662343].$$

- **Lower bound ($\mu_2 \ge 2631/1000 = 2.631$):** Proved from first principles by `run.py` with zero external data, advancing the best refereed lower bound ($2.6275696$, Pinho 2024) by $+0.0034304$.
- **Upper bound ($\mu_2 \le 2662343/1000000 = 2.662343$):** Permitted refereed upper bound of Couronné, *Journal of Statistical Physics* (2025), `arXiv:2211.16146`, explicitly authorized by the problem specification for one-sided lower-bound claims.

---

## Analytic Reduction to a Finite Certified Computation

### 1. Bridge Renewal and the Sufficient Condition $\sum_{w \ge 1} I_w(z) > 1$

Let $b_n$ denote the number of $n$-step Hammersley–Welsh bridges on $\mathbb{Z}^2$ (self-avoiding walks starting at $(0,0)$ with first step $+e_1$, staying strictly inside $0 \le x < w$ except at the endpoints, and exiting rightward at column $x = w-1$). By Hammersley–Welsh (1962), $\lim_{n \to \infty} b_n^{1/n} = \mu_2$, so the bridge generating function $B(z) = \sum_{w \ge 1} B_w(z)$ (where $B_w(z)$ is the vertex-weighted generating function of infinite-height bridges spanning columns $0, \dots, w-1$ at fugacity $z > 0$, weighted $z^{\text{vertices}}$) diverges whenever $z \ge 1/\mu_2$ and converges whenever $z < 1/\mu_2$.

A **1-cut** of a bridge of span $w$ is a vertical line $x = c - \tfrac{1}{2}$ ($1 \le c \le w-1$) crossed by exactly one horizontal edge of the walk. A bridge with no interior 1-cut is **1-irreducible**; let $I_w(z) \ge 0$ be the generating function of 1-irreducible bridges of span $w$. Decomposing every bridge uniquely at its leftmost 1-cut gives the exact renewal identity

$$B_w(z) = I_w(z) + \sum_{k=1}^{w-1} I_k(z)\, B_{w-k}(z) \qquad (w \ge 1),$$

or equivalently $B(z) = \frac{I(z)}{1 - I(z)}$ where $I(z) = \sum_{w \ge 1} I_w(z)$. Since all coefficients $B_w(z), I_w(z)$ are nonnegative and $B(z)$ converges for $0 < z < 1/\mu_2$:

$$\text{If } \sum_{w=1}^{W_{\text{tot}}} I_w(z) > 1 \quad \text{at } z = \frac{p}{q}, \quad \text{then } z \ge \frac{1}{\mu_2}, \quad \text{hence } \mu_2 \ge \frac{q}{p}.$$

In `run.py`, we fix $z = 1000/2631$ and rigorously certify $\sum_{w=1}^{67} I_w(z) \ge 1.0004118663 > 1$ in exact rational (`fractions.Fraction`) arithmetic.

---

### 2. Zero-Exterior-Ray Meet-in-the-Middle Column-Block Engine ($w = 1, \dots, 15$)

For any span $w$, we slice the infinite strip $\{0, \dots, w-1\} \times \mathbb{Z}$ horizontally between rows $y - \tfrac{1}{2}$ and $y + \tfrac{1}{2}$. Because the walk is a planar non-self-intersecting path with one left boundary incidence $L$ at $x = 0$ and one right boundary incidence $R$ at $x = w-1$, the intersection of the walk with a horizontal cut line forms a non-crossing matching on occupied vertical edges (`(` = 1, `)` = 2) plus at most $k \in \{0, 1, 2\}$ open strands (`*` = 3) connected to boundary ports below the cut. Crucially, no balanced pair `( ... )` may enclose an open strand `*` (a Jordan curve in the lower half-strip would trap the open strand). Encoding the $w+1$ active frontier slots (one horizontal edge slot + $w$ vertical edge slots) in 2 bits per slot produces strictly sorted state tables $V_0, V_1, V_2$ with **zero exterior rays**.

Translating vertically so that $y_L \le y_R$ (factor $2$ when $y_L < y_R$ by vertical reflection symmetry):
- $u_0 = (I - T_0)^{-1} e_\emptyset \in \mathbb{R}_{\ge 0}^{V_0}$ counts all loop-free, open-strand-free lower half-strip configurations below $y_L$.
- Attaching $L$ at column $0$ maps $u_0$ into $V_1$ ($f_1$), and horizontal reflection yields the mirror $b_1$ (attaching $R$ at column $w-1$). Iterating $F_1 = (I - T_1)^{-1} f_1$ sums all strip rows strictly between $y_L$ and $y_R$.
- Gluing across the horizontal cut $y = y_R - \tfrac{1}{2}$ via exact 0/1 Catalan connectivity matrices $G_1[k]$ ($V_1 \times V_1 \to$ single $L$–$R$ path, for $y_L < y_R$) and $G_2[k]$ ($V_2 \times V_0 \to$ single $L$–$R$ path, for $y_L = y_R$) gives the exact infinite-height bridge generating function $B_w(z) = B_{\text{same}} + 2 B_{<}$.

#### Exact Multiplier Lower Bound for Small Spans ($w = 1, \dots, 15$)

Define rational multipliers recursively from certified upper bounds $B_j^+ \ge B_j(z)$:

$$q_0 = 1, \qquad q_k = 1 - \sum_{j=1}^{k} B_j^+\, q_{k-j} \qquad (k = 1, \dots, W_{\max}-1).$$

Whenever $q_k > 0$ for all $k = 0, \dots, W_{\max}-1$ (verified explicitly in exact `Fraction` arithmetic), substituting $B_s = I_s + \sum_{j=1}^{s-1} I_j B_{s-j}$ and regrouping coefficients of $I_i$ yields the exact inequality

$$\sum_{i=1}^{W_{\max}} I_i(z) \;\ge\; \sum_{s=1}^{W_{\max}} q_{W_{\max}-s}\, B_s^- =: S_{\text{small}}^-,$$

since the coefficient of $I_i$ on the right-hand side is $q_{W_{\max}-i} + \sum_{r=1}^{W_{\max}-i} q_{W_{\max}-i-r} B_r \le q_{W_{\max}-i} + \sum_{r=1}^{W_{\max}-i} q_{W_{\max}-i-r} B_r^+ = 1$, while every $q_k > 0$ preserves $B_s \ge B_s^-$. This avoids error amplification from nested inclusion-exclusion on $I_{15}$ and requires only the lower bound $B_{15}^-$ at $w = 15$ (no $V_2$ or upper bound at $w = 15$).

---

### 3. Certified 3-Port Halves, Multi-Width $3 \to 3$ Strip Operators, and Disjoint Large-Span Mass ($s = 16, \dots, 67$)

For large spans $s \ge 16$, we bound $I_s(z)$ from below by restricting to 1-irreducible bridges containing at least one **3-cut** (a vertical cut crossed by 3 horizontal edges at heights $y_0 < y_1 < y_2$ with gaps $a = y_1 - y_0 \le G$ and $b = y_2 - y_1 \le G$, where $G = 60$).

1. **3-Port Halves $A_w(a, b)$ and 1-Irreducible Halves $P_w(a, b)$ ($w = 1, \dots, 14$):**
   Let $A_w(a, b)$ be the generating function of strip configurations on $\{0, \dots, w-1\} \times \mathbb{Z}$ entering from the left at $L$ and exiting to the right at 3 ports $R_0 < R_1 < R_2$ in $T$-orientation ($R_0 \sim R_1$ paired internally as a hairpin of gap $a = y_1 - y_0$, and $R_2 \sim L$ as the open strand with gap $b = y_2 - y_1$). Splitting horizontally at the middle port $R_1$ yields two disjoint cases:
   - **Case 1 ($y_L \le y_1 - 1$):** Pairing $(L, R_0)$ in the bottom half ($V_0$) and $(R_1, R_2)$ in the top half ($V_0$) and gluing via the exact Catalan Hamiltonian-cycle matrix $G_0[k]$ enforces a single path $L \to R_2$ plus a disjoint hairpin $R_0 \to R_1$ with no closed loops.
   - **Case 2 ($y_L \ge y_1$):** Bottom half ($V_1$, open strand $R_0$) glued to top half ($V_1$, built via $V_0 \oplus V_2$ with exact linearity merge after column $c = 0$) via $G_1[k]$.
   
   Subtracting leftmost interior 1-cuts gives the exact 1-irreducible 3-port half recurrence:
   $$P_w(a, b) = A_w(a, b) - \sum_{k=1}^{w-1} I_k(z)\, A_{w-k}(a, b),$$
   enclosed with adverse endpoints $[P_w^-, P_w^+]$ for $w = 1, \dots, 13$ and $P_{14}^-$ for $w = 14$.

2. **Exact Multi-Width $3\text{-cut} \to 3\text{-cut}$ Operators $B^{(w)}_{33}, P^{(w)}_{33}, I^{(w)}_{33}$ ($w = 1, \dots, 5$):**
   Given a $T$-orientation input density $X(a, b)$ on the left 3-cut (with $B$-orientation equal to $X^T$ by vertical reflection symmetry), $B^{(w)}_{33}(X) = Y_{TT}(X) + Y_{TB}(X)^T$ gives the exact $T$-orientation density after crossing a strip of width $w$:
   - For $w = 1$: exact closed-form separable monotone ($T \to T$) and hairpin-flip ($T \to T$ and $T \to B$) sums using precomputed exact `Fraction`-bracketed power sums.
   - For $w = 2, 3, 4, 5$: exact 2-exterior-wire, 2-open-strand single-row transfer matrices ($N = 51, 127, 323, 835$ states) constructed in exact `fractions.Fraction` arithmetic, with exact infinite bottom/top steady states restricted to their algebraically reachable subspaces (dimensions $2$ to $30$, spectral radii $0.144$ to $0.725$).
   
   Removing strips with a leftmost interior 1-cut at column $k \in \{1, \dots, w-1\}$ yields the nonnegative linear operator
   $$P^{(w)}_{33}(X) = B^{(w)}_{33}(X) - \sum_{k=1}^{w-1} 2\,\langle P_k^T, X \rangle\, A_{w-k},$$
   where the factor $2$ accounts for both $T$ and $B$ orientations at the right cut. Removing strips with a leftmost interior 3-cut (gap $\le G$) at column $k \in \{1, \dots, w-1\}$ yields the nonnegative linear $\mathcal{C}$-irreducible operator
   $$I^{(u)}_{33}(X) = P^{(u)}_{33}(X) - \sum_{k=1}^{u-1} P^{(u-k)}_{33}\bigl(I^{(k)}_{33}(X)\bigr) \qquad (u = 1, \dots, 5).$$

3. **Recursive Lower Bounds $P_{\text{lb}}[w] \le P_w$ ($w = 15, \dots, 58$):**
   Classifying 1-irreducible 3-port halves of span $w$ by their **rightmost** interior 3-cut (gap $\le G$) in $\{w-5, \dots, w-1\}$ produces 5 pairwise-disjoint subsets, hence $\sum_{u=1}^{5} I^{(u)}_{33}(P_{w-u}) \le P_w$ entrywise. Because each $I^{(u)}_{33}$ is linear with nonnegative matrix entries, induction from $0 \le P_{\text{lb}}[k] \le P_k$ ($k \le 14$) gives rigorous entrywise lower bounds $P_{\text{lb}}[w] \le P_w$ for all $w = 15, \dots, 58$.

4. **Exact 6-Column Shifted First-3-Cut Union (`UNION-6`, $s = 16, \dots, 67$):**
   For each span $s \in \{16, \dots, 67\}$ and any valid starting column $c_0 \in \{1, \dots, 9\}$ with $c_0 + 5 \le s - 1$ and $s - c_0 \le 58$, let $E_c$ denote the set of 1-irreducible bridges of span $s$ having a 3-cut (gap $\le G$) at column $c$. Partitioning $\bigcup_{j=0}^{5} E_{c_0 + j}$ by the **leftmost** 3-cut column $c_0 + j$ gives the exact pairwise-disjoint identity
   $$I_s(z) \;\ge\; \left|\bigcup_{j=0}^{5} E_{c_0 + j}\right|_z \;=\; \sum_{j=0}^{5} 2\,\bigl\langle R_{c_0, j},\; P_{s - c_0 - j}^T \bigr\rangle \;\ge\; \sum_{j=0}^{5} 2\,\bigl\langle R_{c_0, j}^-,\; P_{\text{lb}}[s - c_0 - j]^T \bigr\rangle,$$
   where $R_{c_0, 0} = P_{c_0}$ and $R_{c_0, j} = P_{c_0 + j} - \sum_{u=1}^{j} P^{(u)}_{33}(R_{c_0, j-u})$ counts 1-irreducible 3-port halves of span $c_0 + j$ with no 3-cut in $\{c_0, \dots, c_0 + j - 1\}$. Because distinct spans $s$ are pairwise disjoint, maximizing over valid $c_0 \in \{1, \dots, 9\}$ independently for each $s$ and summing over $s = 16, \dots, 67$ yields a rigorous lower bound $S_{\text{large}}^- \le \sum_{s=16}^{67} I_s(z)$.

---

## Error Analysis & Arithmetic Soundness

1. **Bit-Exact Scaled Integer Lower Bounds ($V_0, V_1, V_2$):** All lower-bound strip transfers use `int64` scaled by $S = 2^{40}$, with exact integer division `(s * p) // q` (floor). Every `np.bincount` accumulation enforces `max_indegree <= 8` (checked explicitly on `ops`) and `max(vec_int) <= 2^48`, guaranteeing every intermediate bin sum is strictly below $8 \cdot 2^{48} = 2^{51} \ll 2^{53}$, so IEEE-754 `float64` represents the sum with **zero rounding error**, followed by an explicit `s_mx * p + q < 2^62` overflow guard.
2. **Certified Infinite-Height Upper Bounds:** All upper-bound transfers use outward-rounded IEEE-754 arithmetic via Higham's Theorem 3.1 ($\text{fl}(AB) \in [(1 - \gamma_d)AB, (1 + \gamma_d)AB]$ with conservative factors $1 \pm 2du$, $u = 2^{-53}$, plus subnormal padding `1e-300` and `np.nextafter` outward steps on subtractions and divisions).
   - For $V_0, V_1$ infinite-height sums, after $M_0, M_1$ iterations we certify entrywise contraction $T r \le \gamma r$ ($\gamma < 1$) and add the outward-rounded geometric tail $\frac{\gamma}{1-\gamma} r$.
   - For $B^{(w)}_{33}$ infinite steady states ($w = 2..5$), we restrict to the exact algebraically reachable subspace (every nonzero entry of the exact `Fraction` matrices is $\ge z^5 > 0.007$) and certify an explicit positive Neumann witness $y > 0$ satisfying $m := \text{sub\_lo}(y, (Ty)^+) > 0$ entrywise, proving $\rho(T) < 1$ and $(I - T)^{-1} r \le \alpha y$ where $\alpha = \max_i (r_i / m_i)$ rounded upward.
3. **Exact Rational Final Verification:** All rational powers $z^k$, $w=1$ closed forms, $B^{(2..5)}_{33}$ transfer matrices, $I_w$ bounds, multipliers $q_k$, and the final total mass $S_{\text{small}}^- + S_{\text{large}}^- > 1$ are verified in exact `fractions.Fraction` arithmetic.

---

## Local Verification & Resource Profile

Executed locally on 1 CPU core (`OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 /usr/bin/time -l python3 -I run.py`, Python 3.12, `numpy==2.2.6`, zero network):

- **Certified totals at $z = 1000/2631$ ($\mu_{\text{lo}} = 2.631$):**
  - $S_{\text{small}}$ ($w = 1, \dots, 15$): $\ge 0.9873976396$
  - $S_{\text{seam}}$ ($s = 16, \dots, 30$): $\ge 0.0116572233$
  - $S_{\text{corr}}$ ($s = 31, \dots, 67$): $\ge 0.0013570034$
  - **Total certified mass:** $\ge 1.0004118663 > 1$ (margin $+4.118 \times 10^{-4}$).
- **Stdout output:** `{"interval": ["2631/1000", "2662343/1000000"]}`
- **Runtime (1 core, Apple M5):** `103.65 s` real (`101.15 s` user)
- **Peak RSS:** `1,345,617,920` bytes (`1.25 GiB`, comfortably inside the `2 GiB` sandbox limit).

---

## References & Disclosure

- J. M. Hammersley and D. J. A. Welsh, "Further results on the rate of convergence to the connective constant of the hypercubical lattice," *Quart. J. Math. Oxford* (2) **13** (1962), 108–110.
- N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM (2002), Theorem 3.1.
- R. Pinho, "Improved lower bounds on the connective constant of self-avoiding walks on the square lattice" (2024), establishing the prior lower benchmark $2.6275696$.
- O. Couronné, "An improved upper bound for the connective constant of the square lattice," *Journal of Statistical Physics* (2025), `arXiv:2211.16146` (source of the permitted refereed upper endpoint `2662343/1000000`).
- **Tools & Disclosure:** Developed and verified with Antigravity (`gemini-3.1-pro`) using Python 3.12 (`fractions`, `json`, `sys`, `time`) and `numpy==2.2.6`. All mathematical identities, interval bounds, and small-width transfer operators were independently cross-checked against brute-force lattice DFS and exact rational oracles.

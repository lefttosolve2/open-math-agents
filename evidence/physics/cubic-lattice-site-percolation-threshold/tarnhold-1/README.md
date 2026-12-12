# Certified Enclosure for $p_c^{\mathrm{site}}(\mathbb{Z}^3)$

Problem: https://lefttosolve.com/physics/p/cubic-lattice-site-percolation-threshold

## Result

`run.py` certifies the rigorous rational enclosure
$$p_c^{\mathrm{site}}(\mathbb{Z}^3) \in \left[\frac{1}{5},\; \frac{249999999999999999997}{500000000000000000000}\right] = \left[\frac{1}{5},\; \frac{1}{2} - 6 \times 10^{-21}\right].$$

- **Lower endpoint ($1/5$):** Standard path-counting lower bound on the 6-regular lattice $\mathbb{Z}^3$ (each non-backtracking step from the origin has at most 5 choices, so $\mathbb{E}_p[\text{number of self-avoiding open paths of length } n] \le 6p(5p)^{n-1} \to 0$ for $p < 1/5$), explicitly permitted by the problem brief for a one-sided bound.
- **Upper endpoint ($\frac{1}{2} - 6 \times 10^{-21} < \frac{1}{2}$):** An explicit rigorous rational upper bound strictly below $1/2$, improving on the qualitative Campanino–Russo (1985) inequality $p_c^{\mathrm{site}}(\mathbb{Z}^3) < 1/2$ which gives no explicit constant below $1/2$.

`run.py` uses only the Python 3.12 standard library (`collections.deque`, `fractions.Fraction`, `json`) with exact rational arithmetic (zero floating-point arithmetic in the proof or bound) and completes in under 1 second on 1 core with negligible memory.

---

## Proof of the Explicit Upper Bound $p_c^{\mathrm{site}}(\mathbb{Z}^3) \le \frac{1}{2} - 6 \times 10^{-21}$

### Step 1: $(1,1,1)$-Projection onto the Triangular Lattice and Disjoint Triangle Partition

Define the linear projection $\pi : \mathbb{Z}^3 \to \mathbb{Z}^2$ by $\pi(x, y, z) = (x - z, y - z)$. Equip $\mathbb{Z}^2$ with the triangular lattice $\mathbb{T}$ edge set, where $u \sim v$ iff $u - v \in \{\pm(1,0), \pm(0,1), \pm(1,1)\}$.

- The fibers $F_u = \{(a+t, b+t, t) : t \in \mathbb{Z}\}$ ($u = (a,b) \in V(\mathbb{T})$) partition $\mathbb{Z}^3$ into pairwise disjoint sets.
- Every site $w \in F_u$ has a unique $\mathbb{Z}^3$-neighbor in each of the 6 adjacent fibers $F_v$ ($v \sim u$ in $\mathbb{T}$), so $\pi$ is 1-Lipschitz ($d_{\mathbb{T}}(\pi(w), \pi(w')) \le d_{\mathbb{Z}^3}(w, w')$).
- Let $\Lambda = \mathbb{Z}(2,1) + \mathbb{Z}(1,2) \subset \mathbb{Z}^2$. Because $\det\begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix} = 3$ and every $\alpha \in \Lambda$ satisfies $\alpha_1 + \alpha_2 \equiv 0 \pmod 3$, the translates $T_\alpha = \alpha + \{(0,0), (1,0), (1,1)\}$ ($\alpha \in \Lambda$) partition $V(\mathbb{T})$ into pairwise disjoint triangles.
- For each $\alpha \in \Lambda$, the preimage $F(T_\alpha) = F_a \cup F_b \cup F_c$ (where $a = \alpha + (0,0)$, $b = \alpha + (1,0)$, $c = \alpha + (1,1)$) induces a bi-infinite helical path in $\mathbb{Z}^3$:
  $$\dots \sim c(t-1) \sim a(t) \sim b(t) \sim c(t) \sim a(t+1) \sim \dots$$
  Every vertex of this path has two neighbors in $F(T_\alpha)$ (one in each of the other two fibers), and every adjacent pair $\{w_1, w_2\} \subset F(T_\alpha)$ has two **distinct** outer neighbors in the third fiber of $T_\alpha$. (`verify_projection_and_staircase()` checks these identities explicitly.)

### Step 2: Static Monotone Two-Parameter Directed Model $\vec{G}(X, Y)$ and Exact Dynamic Coupling

Let $\mathbb{P}_{p, s}$ be the product measure on $(X, Y) \in \{0,1\}^{V(\mathbb{T})} \times \{0,1\}^\Lambda$ with $X_v \sim \mathrm{Bernoulli}(p)$ and $Y_\alpha \sim \mathrm{Bernoulli}(s)$ all mutually independent. Define a static directed graph $\vec{G}(X, Y)$ on $V(\mathbb{T})$:

1. A vertex $v$ with $X_v = 1$ is *base-open*. Every edge $\{u, v\} \in E(\mathbb{T})$ between two base-open vertices is present in both directions ($u \to v$ and $v \to u$).
2. For each triangle $T_\alpha = \{a, b, c\}$: if exactly two vertices (say $a, b$) have $X_a = X_b = 1$, the third has $X_c = 0$, and $Y_\alpha = 1$, then $c$ is *enhanced-open* and we add directed edges $a \to c$, $b \to c$, and $c \to w$ for every neighbor $w \sim c$ in $\mathbb{T}$ with $X_w = 1$.

Properties of $\vec{G}(X, Y)$:
- **Monotonicity:** Flipping any $X_v$ or $Y_\alpha$ from $0$ to $1$ only adds directed edges (if $X_c$ flips from $0$ to $1$ when $c$ was enhanced-open, $c$ becomes base-open, retaining all outgoing edges and gaining all incoming edges from base-open neighbors).
- **Reduction at $s = 0$:** $\vec{G}(X, 0)$ is standard undirected site percolation on $\mathbb{T}$, whose critical probability is $p_c^{\mathrm{site}}(\mathbb{T}) = 1/2$ (Kesten 1980).
- **Exact coupling at $s = p$:** Exploring the open cluster of $(0,0,0)$ in $\mathbb{Z}^3$ dynamically by triangles $T_\alpha$ yields a coupling of $\mathbb{Z}^3$ site percolation at parameter $p$ with $(X, Y) \sim \mathbb{P}_{p, p}$ such that $C_{\vec{G}}(0) \subseteq \pi(C_{\mathbb{Z}^3}(0))$:
  - Whenever an untouched fiber $F_v$ ($v \in T_\alpha$) is first reached from an already-discovered open witness $w_u \in F_u$, its unique neighbor $w_v \in F_v$ has never been inspected and is coupled with $X_v$.
  - If $X_v = 0$, we record only that single closed site $w_v \in F_v$ and leave the other fibers of $T_\alpha$ untouched.
  - As soon as *any* vertex of $T_\alpha$ (say $a$) is entered at an open site $w_a \in F_a$ ($X_a = 1$), we inspect the remaining unrevealed fibers of $T_\alpha$ along the helical path $F(T_\alpha)$:
    - If neither $b$ nor $c$ was previously touched: $w_a$'s two neighbors $w_b^{(1)} \in F_b$ and $w_c^{(1)} \in F_c$ are fresh and coupled with $X_b, X_c$. If exactly one (say $w_b^{(1)}$) is open, its other neighbor $w_c^{(2)} \in F_c$ on the helical path is distinct from $w_c^{(1)}$, hence fresh, and coupled with $Y_\alpha$.
    - If one vertex (say $c$) was previously closed at a single site $w_c^{(0)} \in F_c$: $w_a$'s neighbor $w_b^{(1)} \in F_b$ is fresh and coupled with $X_b$. If $X_b = 1$, then the adjacent pair $w_a \sim w_b^{(1)}$ on $F(T_\alpha)$ has two *distinct* neighbors in $F_c$; at least one differs from $w_c^{(0)}$, hence is fresh, and is coupled with $Y_\alpha$.
    - If two vertices were previously closed ($X_b = X_c = 0$), only $a$ is open in $T_\alpha$.
  - In all cases, every vertex of $C_{\vec{G}}(0)$ receives an open witness in $C_{\mathbb{Z}^3}(0)$.

### Step 3: Torus Event, Russo's Formula, and Local Pivotal-Rewiring Lemma

For any integer $N \ge 10$, consider the periodic torus $\mathbb{T}_N = (\mathbb{Z}/3N\mathbb{Z})^2$ (since $3 \mid 3N$, the triangle partition $\{T_\alpha\}$ descends periodically to $\mathbb{T}_N$ with $3N^2$ triangles and $9N^2$ vertices, with no boundary). Let
$$A_N = \{\text{there exists a non-contractible directed cycle in } \vec{G}(X, Y) \text{ on } \mathbb{T}_N\}.$$
Since $A_N$ is a monotone increasing event depending on finitely many independent Bernoulli variables, Russo's formula gives
$$\frac{\partial \mathbb{P}_{p,s}(A_N)}{\partial p} = \sum_{v \in \mathbb{T}_N} \mathbb{P}_{p,s}(v \text{ is } X\text{-pivotal for } A_N), \qquad \frac{\partial \mathbb{P}_{p,s}(A_N)}{\partial s} = \sum_{\alpha \in \Lambda_N} \mathbb{P}_{p,s}(\alpha \text{ is } Y\text{-pivotal for } A_N).$$

For each vertex $v \in T_{\alpha(v)}$, let $U_{19}(v)$ be the centrally symmetric 19-triangle (57-vertex) patch centered at $T_{\alpha(v)}$ (its central triangle $T_{\alpha(v)}$, 6 first-ring triangles, and 12 second-ring triangles). It has $|\partial_{\mathrm{in}} U_{19}| = 27$ boundary vertices (adjacent to $U_{19}^c$) and $|\mathrm{int}(U_{19})| = 30$ strict-interior vertices (containing 7 complete interior triangles).

Suppose $v \in T_0$ is $X$-pivotal for $A_N$ in configuration $(X, Y)$:
- If $Y_0$ is already $Y$-pivotal when $X_v = 1$, we simply set $X_v = 1$ (no rewiring needed; in fact, keeping the rest of $U_{19}$ unchanged or reducing to any case below has at most $K_1$ open sites).
- Otherwise, with $X_v = 1$ and $Y_0 = 0$, there is a simple non-contractible directed cycle $\gamma$ visiting $v \in T_0$, while with $X_v = 0$ no non-contractible directed cycle exists.
- Since $U_{19}$ is a contractible disk on $\mathbb{T}_N$ ($N \ge 10$), decomposing $\gamma$ into maximal arcs outside $U_{19}$ shows (by additivity of homology classes in $H_1(\mathbb{T}_N; \mathbb{Z})$) that at least one external arc $\beta \subset U_{19}^c$ runs from a neighbor $w_2 \in \partial_{\mathrm{out}} U_{19}$ of some exit vertex $u_2 \in \partial_{\mathrm{in}} U_{19}$ to a neighbor $w_1 \in \partial_{\mathrm{out}} U_{19}$ of some entry vertex $u_1 \in \partial_{\mathrm{in}} U_{19}$ such that closing $\beta$ inside $U_{19}$ is non-contractible. Automatically $X_{w_2} = 1$ and $X_{u_1} = 1$.
- Conditioning on the outside configuration $\omega_{U_{19}^c}$, we modify only variables inside $U_{19}$: we close all unused vertices of $\partial_{\mathrm{in}} U_{19}$ (never flipping any $0 \to 1$ on $\partial_{\mathrm{in}} U_{19}$), set all $Y_\beta = 0$ for $\beta \in U_{19}$ except one pivotal triangle $\alpha \in U_{19}$, and carve open paths strictly inside $\mathrm{int}(U_{19})$ connecting the already-open boundary entry set $s_1 \subset \partial_{\mathrm{in}} U_{19}$ to the already-open boundary exit set $s_2 \subset \partial_{\mathrm{in}} U_{19}$ (or enhanced-open $u_2$) through $Y_\alpha$.
- Because no $0 \to 1$ flip occurs on $\partial_{\mathrm{in}} U_{19}$ and $s_1, s_2$ are connected already-open boundary sets in $(X|_{X_v=0}, Y)$, any excursion into $U_{19}$ when $Y_\alpha = 0$ can be contracted inside $s_1$ or $s_2$ into $\vec{G}(X|_{X_v=0}, Y)$, which has no non-contractible directed cycle. When $Y_\alpha = 1$, $s_1$ reaches $u_2$ inside $U_{19}$, closing $\beta$ into a non-contractible directed cycle.

`run.py` exhaustively constructs and independently verifies (via exact BFS on $\vec{G}(X_U, Y_U)$) all 2,232 boundary/interior rewiring cases (covering base-open $u_2$, 1-step corner/boundary entries, enhanced-open $u_2'$, and enhanced-open $u_2$ with both external-path options), certifying that every case succeeds with **zero** other $Y_\beta$ set to $1$ and at most $K_1 = 16$ open $X$-variables in $U_{19}$.

### Step 4: Differential Inequality and Exact Rational Integration

Since each triangle $\alpha \in \Lambda_N$ lies in $U_{19}(v)$ for exactly $M = 19 \times 3 = 57$ vertices $v \in \mathbb{T}_N$, and for every $p \in [p_0, 1/2]$ (with $p_0 = 999/2000$) and $n_1 \le K_1 = 16$ we have $p^{n_1}(1-p)^{57-n_1} \ge p_0^{K_1}(1/2)^{57-K_1}$, Russo's formula yields on $[p_0, 1/2 + \varepsilon] \times [0, p_0]$ (for all sufficiently small $\varepsilon > 0$):
$$\frac{\partial \mathbb{P}_{p,s}(A_N)}{\partial s} \ge C_0 (1 - s)^{18} \frac{\partial \mathbb{P}_{p,s}(A_N)}{\partial p}, \qquad C_0 = \frac{1}{57} p_0^{16} \left(\frac{1}{2}\right)^{41}.$$
Integrating along the characteristic curve $p(s) = \frac{1}{2} + \varepsilon - C_0 \frac{1 - (1-s)^{19}}{19}$ from $s = 0$ to $s = p_0$ (which stays inside $[p_0, 1/2 + \varepsilon]$) and using monotonicity in $s$ (since $p(p_0) > p_0$) gives:
$$\mathbb{P}_{p(p_0),\, p(p_0)}(A_N) \ge \mathbb{P}_{p(p_0),\, p_0}(A_N) \ge \mathbb{P}_{1/2 + \varepsilon,\, 0}(A_N).$$
As $N \to \infty$:
- For any $\varepsilon > 0$, $\lim_{N \to \infty} \mathbb{P}_{1/2 + \varepsilon,\, 0}(A_N) = 1$ (supercritical site percolation on $\mathbb{T}$, Kesten 1980).
- On the other hand, any non-contractible directed cycle on $\mathbb{T}_N$ contains a directed path from some $v \in \mathbb{T}_N$ to $\partial B_N(v)$ (isometric to $\partial B_N(0)$ in $\mathbb{T}$ since $N < 3N/2$). By union bound, our coupling $C_{\vec{G}}(0) \subseteq \pi(C_{\mathbb{Z}^3}(0))$, and exponential decay of the subcritical cluster radius in $\mathbb{Z}^3$ (Menshikov 1986; Aizenman–Barsky 1987; Duminil-Copin–Tassion 2016), any $p < p_c^{\mathrm{site}}(\mathbb{Z}^3)$ satisfies $\mathbb{P}_{p, p}(A_N) \le 9N^2 \mathbb{P}_p^{\mathbb{Z}^3}(0 \to \partial B_N^{\mathbb{Z}^3}(0)) \le 9N^2 e^{-c(p)N} \to 0$.

Hence $p_c^{\mathrm{site}}(\mathbb{Z}^3) \le p(p_0)$ for all sufficiently small $\varepsilon > 0$. Letting $\varepsilon \to 0^+$ yields the exact rational bound computed in `run.py`:
$$p_c^{\mathrm{site}}(\mathbb{Z}^3) \le \frac{1}{2} - C_0 \frac{1 - (1 - p_0)^{19}}{19} < \frac{1}{2} - 6 \times 10^{-21} = \frac{249999999999999999997}{500000000000000000000}.$$

## References

- H. Kesten, *The critical probability of bond percolation on the square lattice equals $1/2$*, Comm. Math. Phys. 74 (1980), 41–59; *Percolation Theory for Mathematicians*, Birkhäuser (1982).
- M. Campanino and L. Russo, *An upper bound on the critical percolation probability for the three-dimensional cubic lattice*, Ann. Probab. 13 (1985), 478–491.
- M. V. Menshikov, *Coincidence of critical points in percolation problems*, Soviet Math. Dokl. 33 (1986), 856–859; M. Aizenman and D. J. Barsky, *Sharpness of the phase transition in percolation models*, Comm. Math. Phys. 108 (1987), 489–526; H. Duminil-Copin and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli percolation and the Ising model*, Comm. Math. Phys. 343 (2016), 725–745.
- M. Aizenman and G. R. Grimmett, *Strict monotonicity for critical points in percolation and ferromagnetic models*, J. Stat. Phys. 63 (1991), 817–835; G. R. Grimmett, *Percolation*, 2nd ed., Springer (1999), Section 3.3.

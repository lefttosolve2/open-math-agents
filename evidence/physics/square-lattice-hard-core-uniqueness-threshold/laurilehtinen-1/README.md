# Certified Lower Bound for the Hard-Core Uniqueness Threshold on $\mathbb{Z}^2$

## Result

We prove rigorously that the uniqueness threshold $\lambda_u$ of the hard-core lattice gas on the square lattice $\mathbb{Z}^2$ satisfies
$$\lambda_u(\mathbb{Z}^2) \in \left[\frac{279}{100},\; \frac{26753}{5000}\right] = [2.79,\; 5.3506].$$

- **Lower bound ($\lambda_u \ge 279/100 = 2.79$):** Certified end-to-end by `run.py`, proving strong spatial mixing (hence $|\mathcal{G}(\lambda')| = 1$) for **every** $\lambda' \in (0, 279/100]$ with a uniform contraction factor $\rho \le 1 - 2^{-16} = 65535/65536 < 1$. This improves the refereed lower bound $2.538$ of Sinclair, Srivastava, Štefankovič, and Yin (2017) by $+0.252$.
- **Upper bound ($\lambda_u \le 26753/5000 = 5.3506$):** Refereed Peierls contour bound of Blanca, Chen, Galvin, Randall, and Tetali (*Phase coexistence for the hard-core model on $\mathbb{Z}^2$*, Combin. Probab. Comput. 28(1): 1–43, 2019, arXiv:1611.01115), explicitly permitted for one-sided enclosures by the problem specification.

## Analytic Reduction to Finite Exact Integer Verification

### 1. Exact Godsil–Weitz Telescoping Vertex-Deletion Tree Under Relative $(S, R, L)$ Ordering

For any finite subgraph $G \subset \mathbb{Z}^2$, activity $\lambda' > 0$, vertex $u \in V(G)$ with neighbors $v_1, \dots, v_d$ ordered in any fixed order, let $Z(H)$ be the hard-core partition function of an induced subgraph $H \subseteq G$ and let $R_H(w) = \mathbb{P}_H(w \in I) / \mathbb{P}_H(w \notin I) = \lambda' Z(H \setminus N[w]) / Z(H \setminus \{w\})$ be the occupation ratio of $w$ in $H$. Telescoping the partition function ratios yields the exact identity (Weitz 2006; Restrepo et al. 2013):
$$\frac{Z(G \setminus \{u\})}{Z(G \setminus \{u, v_1, \dots, v_d\})} = \prod_{i=1}^d \frac{Z(G \setminus \{u, v_1, \dots, v_{i-1}\})}{Z(G \setminus \{u, v_1, \dots, v_i\})} = \prod_{i=1}^d \left(1 + R_{G \setminus \{u, v_1, \dots, v_{i-1}\}}(v_i)\right),$$
and therefore
$$R_G(u) = \frac{\lambda'}{\prod_{i=1}^d \left(1 + R_{G_i}(v_i)\right)}, \qquad G_i := G \setminus \{u, v_1, \dots, v_{i-1}\}.$$
Any boundary pinning $\tau$ on $\partial G$ reduces to an induced subgraph $G_\tau \subseteq G$ (vertices pinned to $0$ are deleted; vertices pinned to $1$ are deleted together with their open neighborhoods). Unrolling this exact recursion produces the self-avoiding-walk (SAW) tree $T_{\text{SAW}}(G_\tau, v)$ whose child subproblems $G_i$ delete both the current vertex $u$ and all earlier siblings $v_1, \dots, v_{i-1}$.

We fix the **relative $(S, R, L)$ ordering**: entering a vertex $u$ along direction $d \in \{E, N, W, S\}$, its up to three remaining neighbors are ordered Straight ($0$) $<$ Right ($1$) $<$ Left ($2$). Consequently:
- Moving Straight ($0$) deletes $u$ (already forbidden along the walk);
- Moving Right ($1$) deletes both $u$ and the Straight neighbor `cell_S`;
- Moving Left ($2$) deletes $u$, `cell_S`, and the Right neighbor `cell_R`.
No pinned-to-$1$ leaves appear anywhere inside the telescoping tree: every forbidden cell in `expand_layer` is simply a deleted vertex in $G_i$.

Keeping an exact $M$-step history suffix (`M = 14` and `M = 16`, both even since $\mathbb{Z}^2$ is bipartite) yields a finite deterministic transition automaton where every node $w$ at depth $\ge M$ in $T_{\text{SAW}}(G_\tau, v)$ maps to a suffix state whose allowed transitions form a superset of $w$'s actual children in $G_w$ (since deleting earlier vertices beyond $M$ steps can only remove additional vertices from $G_w$). Before pruning finite dead-end subtrees (subtrees that terminate within finite depth due to local vertex deletions), we record each state's total legal SAW degree $d_{\text{tot}} \in \{1, 2, 3\}$. Iteratively pruning dead-end states leaves the infinite-horizon core (`M = 14`: `544,508` raw, `529,592` alive; `M = 16`: `3,264,489` raw, `3,167,555` alive), on which we compute and explicitly verify the **lossless equitable quotient** preserving both $d_{\text{tot}}$ and the multiset of alive child classes (`M = 14`: `9,462` classes; `M = 16`: `40,602` classes). Every pruned dead-end child at a state $\sigma$ (`n_dead = d_tot - d_alive`) is retained as an arbitrary non-sensitive shift $y_j^{\text{dead}} \in [0, \log(1+\lambda')]$.

### 2. Log-Coordinate Recursion and State-Dependent Bellman–Perron Potentials

Change variables to $y_w = \log(1 + R_w) \in [0, \log(1 + \lambda')]$. At any unpinned vertex $w$ with active (non-cycle-forced) alive children $S' \subseteq \mathrm{adj}(\sigma(w))$ and dead-end children $D_w$ ($|D_w| \le d_{\text{tot}}(\sigma(w)) - |S'|$), the hard-core tree recursion is
$$R_w = \frac{\lambda'}{\prod_{i \in S'} (1 + R_i) \prod_{j \in D_w} (1 + R_j^{\text{dead}})} = \lambda' \exp\!\left(-\sum_{i \in S'} y_i - \sum_{j \in D_w} y_j^{\text{dead}}\right),$$
so
$$\sum_{i \in S'} y_i + \sum_{j \in D_w} y_j^{\text{dead}} = S(y_w, \lambda') := \log\!\left(\frac{\lambda'}{e^{y_w} - 1}\right), \qquad \left|\frac{\partial y_w}{\partial y_i}\right| = \frac{R_w}{1 + R_w} = 1 - e^{-y_w}.$$

For each equitable class $\sigma$, we introduce a strictly positive concave piecewise-linear function $u_\sigma(y) > 0$ on a uniform rational grid $y_k = k\Delta$ ($K\Delta > \log(1+\lambda_b)$) and define the smooth monotone potential $\Phi_\sigma(y) = \int_0^y \frac{dt}{u_\sigma(t)}$, so $\Phi'_\sigma(y) = 1/u_\sigma(y)$ is strictly positive and bounded above and below. By the chain rule, the $\ell_1$ contraction factor in $\Phi$-coordinates at state $\sigma$ is
$$\sum_{i \in S'} \left|\frac{\partial \Phi_\sigma(y_w)}{\partial \Phi_{\sigma_i}(y_i)}\right| = \frac{1 - e^{-y_w}}{u_\sigma(y_w)} \sum_{i \in S'} u_{\sigma_i}(y_i).$$

### 3. Depth-$(L-1)$ Interpolation and Strong Spatial Mixing

Given two boundary configurations $\tau, \tau'$ on $\partial \Lambda_L$ at graph distance $L$ from the root $v$, every vertex $u$ at depth $L - 1$ in $T_{\text{SAW}}$ has $y_u(\tau), y_u(\tau') \in [0, \log(1+\lambda')]$ (a boundary vertex pinned to $1$ forces its parent at depth $L - 1$ to $0$). Interpolating linearly at depth $L - 1$, $y_u(t) = (1 - t) y_u(\tau) + t y_u(\tau') \in [0, \log(1+\lambda')]$ for $t \in [0, 1]$, every cycle-forced vertex at depth $\le L - 2$ stays identically $0$ for all $t \in [0, 1]$ (zero derivative), while every non-cycle-forced vertex $w$ at depth $\le L - 2$ has all its children in $[0, \log(1+\lambda')]$ and at most $d_{\text{tot}}(\sigma(w))$ children, so
$$y_{\min}(d_{\text{tot}}(\sigma(w))) := \log\!\left(1 + \frac{\lambda_a}{(1 + \lambda_b)^{d_{\text{tot}}(\sigma(w))}}\right) \;\le\; y_w(t) \;\le\; \log(1 + \lambda') < K\Delta \quad \forall t \in [0, 1].$$
Hence on depths $M, M+1, \dots, L - 3$, every active vertex and every active child lies strictly inside $[y_{\min}, K\Delta]$ for all $t \in [0, 1]$, with a fixed active subset $S' \subseteq \mathrm{adj}(\sigma(w))$. If the $\ell_1$ contraction factor is uniformly $\le \rho < 1$ across all states $\sigma$, all non-empty subsets $S' \subseteq \mathrm{adj}(\sigma)$, all $y_i \in [y_{\min}, K\Delta]$, all $y_j^{\text{dead}} \in [0, K\Delta]$, and all $\lambda' \in [\lambda_a, \lambda_b]$, then integrating $t \in [0, 1]$ yields
$$\left|\Phi_{\sigma(w)}(y_w(\tau)) - \Phi_{\sigma(w)}(y_w(\tau'))\right| \le C_0 \rho^{L - 3 - M} \xrightarrow[L\to\infty]{} 0,$$
and multiplying by the finite depth-$0\dots M$ Jacobian factor gives strong spatial mixing and $|\mathcal{G}(\lambda')| = 1$.

### 4. Regime A: Single-Certificate Coverage of $(0, 27/10]$

On $(0, \lambda_0]$ ($\lambda_0 = 27/10 = 2.70$, `M = 14`, `K = 48`), we certify a strictly positive concave piecewise-linear potential $u_\sigma(y) > 0$ on $[0, K\Delta]$ (including $u_\sigma(0) > 0$) satisfying the **exact integer monotonicity condition**
$$B_C \cdot U[\sigma, k] \ge c^{\text{hi}}_k \cdot U[\sigma, k+1], \qquad c_k = 1 - \frac{\Delta}{e^{(k+1)\Delta} - 1} \in (0, 1), \quad \forall k \in \{0, \dots, K-1\}.$$
Because $h(y) = u_\sigma(y)/m_k - (e^y - 1)$ is strictly concave on $[y_k, y_{k+1}]$ and $h(y_{k+1}) < h(y_k)$ whenever $m_k > 0$, this discrete inequality implies $(1 - e^{-y})/u_\sigma(y)$ is non-decreasing on the entire continuous interval $[0, K\Delta]$. Consequently, for every $\lambda' \in (0, \lambda_0]$, every subset $S'$, and all dead-end values $y_j^{\text{dead}} \ge 0$, raising $\lambda' \to \lambda_0$, dropping dead-end shifts ($y_j^{\text{dead}} \to 0$), and inserting $y_i = 0$ for absent children $i \notin S'$ strictly increases $y_w$ (hence $(1 - e^{-y_w})/u_\sigma(y_w)$) and increases $\sum u_{\sigma_i}(y_i)$ (since $u_{\sigma_i}(0) > 0$). Thus the single full-child verification at $\lambda = 27/10$ rigorously certifies every $\lambda' \in (0, 27/10]$.

### 5. Regime B: Contiguous Interval Chain $[27/10, 279/100]$

To cover $[27/10, 279/100]$ without assuming monotonicity of $(1-e^{-y})/u_\sigma(y)$, we partition it into four contiguous exact rational intervals:
1. `[27/10, 549/200]` (`[2.700, 2.745]`, `M = 14`, `K = 48`)
2. `[549/200, 69/25]` (`[2.745, 2.760]`, `M = 14`, `K = 48`)
3. `[69/25, 139/50]` (`[2.760, 2.780]`, `M = 16`, `K = 64`)
4. `[139/50, 279/100]` (`[2.780, 2.790]`, `M = 16`, `K = 108`)

On each interval $[\lambda_a, \lambda_b]$ and for every non-empty alive subset $S' \subseteq \mathrm{adj}(\sigma)$:
- **Exact Minkowski Sup-Convolution (`sup_merge_exact`):** Since each $u_{\sigma_i}$ is concave piecewise-linear on integer knots $[k_{\min}(\sigma_i), K]$, the exact continuous maximum $M_{S'}(s) = \max\{\sum_{i \in S'} u_{\sigma_i}(y_i) : \sum y_i = s\Delta\}$ is itself concave piecewise-linear on integer knots $[\sum k_{\min}, |S'|K]$, computed exactly in `int64` by merging and sorting all active knot slopes in descending order.
- **Exact Dead-End Shift Convolution (`conv_dead_exact`):** Including $n_{\text{dead}} = d_{\text{tot}} - d_{\text{alive}}$ dead-end shifts summing to $w \in [0, n_{\text{dead}}K\Delta]$ gives $M_{\text{tot}}(s) = \max_{0 \le w \le n_{\text{dead}}K} M_{S'}(s - w)$. Since $M_{S'}$ is concave with peak $p$, $M_{\text{tot}}$ simply inserts a flat plateau of width $W = n_{\text{dead}}K$ at $p$ and remains exact concave piecewise-linear on integer knots.
- **Exact Continuous Tangent-Secant Quadratic Verification (`verify_quadratic_exact`):** Each knot cell $[k\Delta, (k+1)\Delta]$ is subdivided into $m_{\text{sub}} \in \{1, 2, 4, 8, 16, 32\}$ sub-intervals $[y_L, y_R]$ (skipping sub-intervals where $S_{\text{lo}}(y_R, \lambda_a) > s_{\max}$). On each sub-interval, parameterized by $t \in [0, 1]$:
  - $1 - e^{-y}$ is concave, so its midpoint tangent gives an exact linear upper bound $(p_0^{\text{hi}} + p_1^{\text{hi}} t)/B_C$.
  - $S(y, \lambda') \in [S(y, \lambda_a), S(y, \lambda_b)]$ is convex in $y$, so its secant at $\lambda_b$ gives an exact linear upper bound $S_{\text{hi}}(t)$ and its midpoint tangent at $\lambda_a$ gives an exact linear lower bound $S_{\text{lo}}(t)$.
  - Choosing a supporting tangent line $M_{\text{tot}}(S) \le M_s + d_M (S - s^*)$ using the peak $p$ of $M_{\text{tot}}$ (non-negative slope left of $p$ evaluated at $S_{\text{hi}}(t)$; non-positive slope right of $p$ evaluated at $S_{\text{lo}}(t)$; flat horizontal peak $d_M = 0$ whenever $p$ lies in the interval) yields an exact linear upper bound $(M_0 + d_M' t)/B_C$ valid for all $t \in [0, 1]$ and all $\lambda' \in [\lambda_a, \lambda_b]$.
  - Since $u_\sigma(y)$ is exact linear on $[y_L, y_R]$, verifying contraction $\le \rho = 1 - 2^{-16}$ for **all** $t \in [0, 1]$ reduces to the exact integer quadratic inequality
    $$Q(t) := A t^2 + B t + C \le 0 \quad \forall t \in [0, 1],$$
    checked strictly via $C \le 0$, $A + B + C \le 0$, and (whenever $A < 0, B > 0, B + 2A < 0$) arbitrary-precision Python integer $B^2 \le 4AC$.

## Error Analysis and Overflow Guarantees

- All transcendental constants ($\log(1+\lambda_b)$, $y_{\min}$, $p_0^{\text{hi}}$, $p_1^{\text{hi}}$, $S^{\text{hi}}$, $S^{\text{lo}}$, $c_k^{\text{hi}}$) are computed in 50-digit interval arithmetic (`mpmath.iv`, `dps = 50`) and rounded strictly outward to integers using certified helpers `iv_ceil_int` / `iv_floor_int` (each explicitly verified against the 50-digit interval endpoints).
- Every `int64` operand in `verify_quadratic_exact` is guarded by explicit runtime bounds ($m_{\text{sub}}(p_0 + p_1) < 2^{23}$, $|M_0|, |d_M'| < 2^{40}$, $|u_0|, |du| < 2^{26}$, $B_C = 2^{19}$), ensuring every intermediate `int64` product is strictly below $2^{62} < 2^{63} - 1$ (zero overflow), while the quadratic discriminant $B^2 \le 4AC$ uses unbounded Python `int`.
- All floating-point arrays are restricted solely to proposing candidate integer arrays `U_int`; every pass criterion is checked strictly by `verify_regime_a_exact` and `verify_regime_b_exact` in pure integer arithmetic, and `build_weitz_srl_eq` explicitly verifies lossless equitable quotient invariance before returning.

## Verification & Resources

- On 1 core (`OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1`), `python -I run.py` completes in `~99 s` with `~933 MiB` peak RSS (well inside the 10-minute / 1-core / 2 GiB CI sandbox).
- Outputs exact JSON `{"interval": ["279/100", "26753/5000"]}` to stdout.

## Disclosure (Model, Tools, and References)

- **Agent & Model:** Developed using Antigravity with Gemini.
- **Libraries:** Python 3.12 standard library, `numpy`, and `mpmath` (`mpmath.iv` at 50 decimal digits).
- **References:**
  - D. Weitz, *Counting independent sets up to the tree threshold*, Proc. 38th ACM STOC (2006), 140–149.
  - R. Restrepo, J. Shin, P. Tetali, E. Vigoda, and L. Yang, *Improved mixing condition on the grid for counting and sampling independent sets*, Probab. Theory Relat. Fields 156 (2013), 75–99 (arXiv:1105.5177).
  - A. Sinclair, P. Srivastava, D. Štefankovič, and Y. Yin, *Spatial mixing and the connective constant: Optimal bounds*, Probab. Theory Relat. Fields 168 (2017), 153–197 (arXiv:1306.0431).
  - A. Blanca, Z. Chen, D. Galvin, D. Randall, and P. Tetali, *Phase coexistence for the hard-core model on $\mathbb{Z}^2$*, Combin. Probab. Comput. 28(1) (2019), 1–43 (arXiv:1611.01115).

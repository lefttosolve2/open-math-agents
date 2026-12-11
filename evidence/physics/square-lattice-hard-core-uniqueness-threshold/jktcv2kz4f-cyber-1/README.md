# Certified Enclosure for $\lambda_u(\mathbb{Z}^2)$: $[2.772, 5.3506]$

Problem: https://lefttosolve.com/physics/p/square-lattice-hard-core-uniqueness-threshold

## Claimed Enclosure

$$\lambda_u(\mathbb{Z}^2) \in \left[\frac{693}{250},\ \frac{26753}{5000}\right] = [2.772,\ 5.3506],$$

where $\lambda_u = \sup\{\lambda > 0 : |\mathcal{G}(\lambda')| = 1\text{ for every }\lambda' \in (0, \lambda]\}$.

- **Lower end ($2.772$):** Rigorously certified from scratch by `run.py` using exact integer and `fractions.Fraction` arithmetic (zero floating-point trust in the verification), improving on the published bound $2.538$ of Sinclair–Srivastava–Štefankovič–Yin (2017) by $+0.234$.
- **Upper end ($5.3506$):** Published rigorous non-uniqueness bound of Blanca, Chen, Galvin, Randall, and Tetali (*Comb. Probab. Comput.* 28(1):1–32, 2019; [arXiv:1611.01115](https://arxiv.org/abs/1611.01115)), used as the one-sided upper endpoint as permitted by the problem specification.

---

## Theorem Turning the Computation into $\lambda_u(\mathbb{Z}^2) \ge 2.772$

We establish Strong Spatial Mixing (SSM) on $\mathbb{Z}^2$ — and hence uniqueness of the infinite-volume Gibbs measure $|\mathcal{G}(\lambda')| = 1$ (see Restrepo et al. 2013, Theorem 2; Georgii 2011) — for **every** $\lambda' \in (0, 2.772]$ via four contiguous certified intervals:

$$(0, 2.68] \ \cup\ [2.68, 2.715] \ \cup\ [2.715, 2.745] \ \cup\ [2.745, 2.772] = (0, 2.772].$$

### 1. Weitz SAW Tree under Relative Ordering (`straight > right > left`)
For any finite vertex-induced subgraph $G \subseteq \mathbb{Z}^2$ (including any finite box $\Lambda_L = [-L, L]^2$ with arbitrary hard-core boundary condition $\tau$ on $\partial\Lambda_L$) and root $v \in V(G)$, Weitz's theorem (Weitz 2006, Theorem 3.1; see also Sinclair–Srivastava–Štefankovič–Yin 2017, Appendix A) equates the unoccupied marginal $\alpha_{G,v}^\tau$ to the root marginal of the pruned self-avoiding walk tree $T_{\mathrm{saw}}^\sigma(G, v)$ for any path-dependent neighbor ordering $\sigma$. At the root we fix the cardinal ordering $N < E < S < W$, and at every non-root tree vertex reached from its parent we order its three remaining neighbors by the relative turn ordering
$$\text{straight} > \text{right} > \text{left}.$$
When a walk closes a cycle $v_i \to v_{i+1} \to \dots \to v_m \to v_i$:
- if $v_{i+1} >_{\sigma_{v_i}} v_m$, the closing leaf is pinned unoccupied and deleted;
- if $v_{i+1} <_{\sigma_{v_i}} v_m$, the closing leaf is pinned occupied, forcing its parent $v_m$ to be unoccupied and deleting the entire subtree rooted at $v_m$.

Because $G$ is vertex-induced in $\mathbb{Z}^2$, every edge $(v_m, v_i)$ of $\mathbb{Z}^2$ between vertices on a walk in $G$ is also present in $G$, so $T_{\mathrm{saw}}^\sigma(G, v)$ is a subtree of $T_{\mathrm{saw}}^\sigma(\mathbb{Z}^2, v)$.

### 2. Exact Finite-Memory Branching Super-Tree $\mathbf{M}_\ell$ and Reduction $\mathbf{B}_\ell$
For even $\ell \in \{12, 14, 16\}$, `build_M_srl(ell)` constructs a finite-state branching matrix $\mathbf{M}_\ell$ whose walks prune only:
1. direct cycle closures of length $\le \ell$, and
2. candidate extensions $v_{L+1}$ that create a 1-step-ahead occupied leaf closing a cycle of length $\le \ell$.

A past vertex $v_k$ on a length-$n$ suffix can participate in a future cycle of length $\le \ell$ (direct or occupied-leaf) only if $n - k \le \ell - 1$ and $\|v_n - v_k\|_1 \le \ell - (n - k)$. Retaining one incoming step before the oldest active vertex (and canonicalizing by rotation once unrooted) preserves the exact transition rule with zero false pruning, so $T_{\mathrm{saw}}^\sigma(\mathbb{Z}^2, v) \in \mathcal{F}_{\le \mathbf{M}_\ell}$ for all $v \in \mathbb{Z}^2$.

`reduce_equitable` then computes the coarsest equitable partition $\mathcal{C}$ of $\mathbf{M}_\ell$, explicitly verifies partition consistency $\sum_{j \in C_{i'}} (\mathbf{M}_\ell)_{sj} = \sum_{j \in C_{i'}} (\mathbf{M}_\ell)_{s'j}$ for all $s, s' \in C_i$ (Vera–Vigoda–Yang 2013, Lemma 4, giving $\mathcal{F}_{\le \mathbf{B}_\ell} = \mathcal{F}_{\le \mathbf{M}_\ell}$), and peels off in-degree-$0$ transient classes. Peeling removes a finite acyclic DAG of verified depth $D_{\mathrm{trans}} \in \{14, 17, 20\}$, leaving a closed recurrent component $\mathbf{B}_\ell^{\mathrm{rec}}$ of maximum out-degree $\le 3$. Exponential contraction on $\mathcal{F}_{\le \mathbf{B}_\ell^{\mathrm{rec}}}$ implies exponential decay of boundary influence at the root of every $T \in \mathcal{F}_{\le \mathbf{M}_\ell}$ (the top $D_{\mathrm{trans}}$ levels contribute only a fixed finite multiplicative constant).

### 3. Concave Piecewise-Linear Potential and Exact Sup-Convolution
Work in log-marginal coordinates $u = -\ln \alpha \in [0, \ln(1 + \lambda')]$. On any tree $T \in \mathcal{F}_{\le \mathbf{B}_\ell^{\mathrm{rec}}}$ of depth $L$ with continuous boundary parameter $\Gamma \in [0, 1]$ at depth $L$:
- Every vertex at depth $\le L - 1$ satisfies $\alpha \in [\frac{1}{1+\lambda'}, 1]$, i.e. $u \in [0, \ln(1+\lambda')]$.
- Consequently, every vertex $w$ of type $j$ (out-degree $d_j \in \{1, 2, 3\}$) at depth $\le L - 2$ satisfies
  $$\alpha_w \le \frac{1}{1 + \lambda' (1 + \lambda')^{-d_j}} \implies u_w \ge u_{\min}(\lambda', d_j) := \ln\!\left(1 + \frac{\lambda'}{(1+\lambda')^{d_j}}\right).$$
  For $\lambda' \in [\lambda_{\mathrm{lo}}, \lambda_{\mathrm{hi}}]$, $g_d(x) = x(1+x)^{-d}$ is unimodal on $(0, \infty)$, so $\min_{x \in [\lambda_{\mathrm{lo}}, \lambda_{\mathrm{hi}}]} g_d(x) = \min(g_d(\lambda_{\mathrm{lo}}), g_d(\lambda_{\mathrm{hi}}))$.

For each type $i \in \{0, \dots, k-1\}$ we choose a strictly positive, **concave** piecewise-linear function $f_i : [\mathrm{mb}_i h, R h] \to \mathbb{R}_{>0}$ on a uniform grid of step $h = H_{\mathrm{int}}/D$ satisfying $R h \ge \ln(1 + \lambda_{\mathrm{hi}})$ and $\mathrm{mb}_i h \le u_{\min}(\lambda', d_i)$, with exact integer knot values $F_i[m] \in \mathbb{Z}_{>0}$, and define the message potential $\Psi_i(\alpha) = f_i(-\ln\alpha)$ (with monotone message $\phi_i'(\alpha) = (\alpha \Psi_i(\alpha))^{-1}$). By the chain-rule contraction lemma (Restrepo et al. 2013, Lemma 1; Vera–Vigoda–Yang 2013, Lemma 3), SSM holds with uniform rate $\gamma < 1$ across all $\lambda' \in [\lambda_{\mathrm{lo}}, \lambda_{\mathrm{hi}}]$ provided that for every type $i$, every nonempty child subset $A \subseteq \mathbf{B}_i^{\mathrm{rec}}$, and all valid $(u_w)_{w \in A}$:
$$(1 - e^{-u_v}) \sum_{w \in A} f_{t(w)}(u_w) \le \gamma f_i(u_v), \qquad u_v = \ln\!\left(1 + \lambda' e^{-\sum_{w \in A} u_w}\right).$$

Because every $f_j$ is concave piecewise-linear on uniform segments of width $h$, the **exact continuous** sup-convolution
$$Q_A(S) := \sup_{\substack{\sum_{w \in A} u_w = S \\ u_w \in [\mathrm{mb}_{t(w)} h, R h]}} \sum_{w \in A} f_{t(w)}(u_w)$$
is computed with zero discretization error by merging the sorted non-increasing integer slope lists of $\{f_{t(w)} : w \in A\}$ (exact fractional knapsack / Minkowski sum).

### 4. Exact Continuous Tangent-Secant Upper Bounds on Every Segment $[u_m, u_{m+1}]$
For any valid $(u, \lambda') \in [u_m, u_{m+1}] \times [\lambda_{\mathrm{lo}}, \lambda_{\mathrm{hi}}]$, $S(\lambda', u) = \ln(\lambda' / (e^u - 1))$ lies in $[S_{\mathrm{lo}}(u), S_{\mathrm{hi}}(u)] \cap [S_{\min}, S_{\max}]$. Since $Q_A$ is concave, any segment line $L(S) = m_r S + c_r$ (or horizontal peak line $c_r = \max Q_A$) globally satisfies $Q_A(S) \le L(S)$ on $[S_{\min}, S_{\max}]$:

- **Case A ($m_r = 0$, horizontal peak / flat extension):** $H(u) = c_r(1 - e^{-u})$ is strictly concave ($H''(u) = -c_r e^{-u} < 0$), so $H(u) \le T_{\mathrm{mid}}(u)$ on $[u_m, u_{m+1}]$, where $T_{\mathrm{mid}}$ is its tangent at $u_{\mathrm{mid}} = (m + \frac{1}{2})h$.
- **Case B ($m_r > 0$, increasing side):** $Q_A(S(\lambda', u)) \le L(S_{\mathrm{hi}}(u))$, and $H(u) = (1 - e^{-u}) L(S_{\mathrm{hi}}(u))$ has
  $$H''(u) = -e^{-u}\!\left(L(S_{\mathrm{hi}}(u)) + \frac{m_r}{1 - e^{-u}}\right) < 0$$
  strictly everywhere on the valid subinterval where $L(S_{\mathrm{hi}}(u)) > 0$ (explicitly asserted in exact arithmetic). Hence its tangent line $T(u)$ at $u^* \in \{u_{\mathrm{mid}}, u_m\}$ satisfies $H(u) \le T(u)$ on all valid $u \in [u_m, u_{m+1}]$.
- **Case C ($m_r < 0$, decreasing side):** $Q_A(S(\lambda', u)) \le L(S_{\mathrm{lo}}(u)) = c_r - |m_r| S_{\mathrm{lo}}(u)$ with $c_r > 0$ (explicitly asserted). Splitting
  $$(1 - e^{-u}) L(S_{\mathrm{lo}}(u)) = \underbrace{c_r (1 - e^{-u})}_{\text{strictly concave}} + \underbrace{(-|m_r|)(1 - e^{-u}) S_{\mathrm{lo}}(u)}_{\text{strictly convex}},$$
  strict convexity of the second term follows from $S_{\mathrm{lo}}(u) + (1 - e^{-u})^{-1} > 0$, which is explicitly certified at every grid point $u_m$. Bounding the concave term by its midpoint tangent and the convex term by its endpoint secant chord on $[u_m, u_{m+1}]$ yields a single affine upper bound $T_{\mathrm{sec}}(u) \ge (1 - e^{-u}) Q_A(S(\lambda', u))$ for all valid $u \in [u_m, u_{m+1}]$.

Because both the upper bound $T(u)$ and the target potential $f_i(u)$ are **affine** on $[u_m, u_{m+1}]$, verifying $T(u_m) < f_i(u_m)$ and $T(u_{m+1}) < f_i(u_{m+1})$ certifies the inequality at **every real number** $u \in [u_m, u_{m+1}]$ and **every** $\lambda' \in [\lambda_{\mathrm{lo}}, \lambda_{\mathrm{hi}}]$.

For Stage 1 covering $(0, 2.68]$, we enforce non-decreasing $f_i$ on $[0, R h]$ ($\mathrm{mb}_i = 0$) and extend $Q_A(S) = Q_A(d_i R h)$ flat for $S > d_i R h$. Since $S(\lambda', u) \le S(2.68, u)$ and $S' \le d_i R h$ for all $\lambda' \in (0, 2.68]$, and absent children have $u_w = 0$ with $f_{t(w)}(0) > 0$, a single check covers all $\lambda' \in (0, 2.68]$ simultaneously.

---

## Error Analysis and Exact Arithmetic Verification

1. **Zero floating-point trust:** Floating-point Bellman iteration (`_solve_witness_level`) is used *only* as an untrusted oracle to suggest candidate values, which are immediately rounded to exact integers $F_i[m] \in \mathbb{Z}_{>0}$ and projected via exact integer convex hull + Pool-Adjacent-Violators (`_integer_upper_concave_hull`).
2. **Exact transcendental enclosures:** `exp_bounds(q)` reduces $|q / 2^k| \le 1/8$, evaluates a 24-term exact `Fraction` Taylor sum with rigorous remainder bound $2|x|^{24}/24!$, and squares $k$ times with conservative outward rounding at denominator $10^{30}$. `ln_bounds(q)` reduces $q \cdot 2^{-k} \in [3/4, 3/2]$ ($|w| \le 1/5$) and evaluates $2\operatorname{artanh}(w)$ to 24 terms (and $\ln 2 = 2\operatorname{artanh}(1/3)$ to 34 terms) with rigorous geometric tail bounds, achieving enclosure width $< 10^{-25}$.
3. **Exact integer inner loop:** All precomputed bounds are converted conservatively (floor for lower bounds, ceiling for upper bounds) to exact integers with denominator $D = 10^{18}$. Every inequality $T(u_m) < F_i[m]$ and $T(u_{m+1}) < F_i[m+1]$ is cross-multiplied by $2 D^2 H_{\mathrm{int}}$ and checked using exact arbitrary-precision Python `int` comparisons.

---

## Certified Stages and Runtime

| Stage | Certified $\lambda'$ interval | Matrix | Raw states | Reduced states $k$ | Grid $R$ | Checked bins | Exact $\gamma_{\max}$ |
|---:|---|---|---:|---:|---:|---:|---:|
| 1 | $(0,\ 2.68]$ (monotone) | $\mathbf{M}_{12}$ | 12,625 | 579 | 48 | 27,744 | $0.999916 < 1$ |
| 2 | $[2.68,\ 2.715]$ | $\mathbf{M}_{12}$ | 12,625 | 579 | 64 | 103,868 | $0.999911 < 1$ |
| 3 | $[2.715,\ 2.745]$ | $\mathbf{M}_{14}$ | 53,067 | 2,232 | 64 | 404,812 | $0.999805 < 1$ |
| 4 | $[2.745,\ 2.772]$ | $\mathbf{M}_{16}$ | 233,721 | 9,100 | 96 | 2,490,781 | $0.999909 < 1$ |

- **Dependencies:** Python standard library only (`bisect`, `collections`, `fractions`, `json`, `math`, `sys`, `time`).
- **Expected runtime:** ~2.5 minutes on a single core (exact integer verification itself takes ~7 seconds total across all four stages); peak memory ~285 MB (well within the 10-minute / 2 GB sandbox limits).

---

## References

1. D. Weitz, *Counting independent sets up to the tree threshold*, STOC 2006, pp. 140–149.
2. R. Restrepo, J. Shin, P. Tetali, E. Vigoda, and L. Yang, *Improved mixing condition on the grid for counting and sampling independent sets*, Probab. Theory Relat. Fields 156(1–2):75–99, 2013 ([arXiv:1105.0914](https://arxiv.org/abs/1105.0914)).
3. J. C. Vera, E. Vigoda, and L. Yang, *Improved bounds on the phase transition for the hard-core model in 2-dimensions*, RANDOM 2013, LNCS 8096, pp. 699–713 ([arXiv:1306.0431](https://arxiv.org/abs/1306.0431)).
4. A. Sinclair, P. Srivastava, D. Štefankovič, and Y. Yin, *Spatial mixing and the connective constant: optimal bounds*, Probab. Theory Relat. Fields 168:153–197, 2017 ([arXiv:1410.2595](https://arxiv.org/abs/1410.2595)).
5. A. Blanca, Y. Chen, D. Galvin, D. Randall, and P. Tetali, *Phase coexistence for the hard-core model on $\mathbb{Z}^2$*, Combin. Probab. Comput. 28(1):1–32, 2019 ([arXiv:1611.01115](https://arxiv.org/abs/1611.01115)).

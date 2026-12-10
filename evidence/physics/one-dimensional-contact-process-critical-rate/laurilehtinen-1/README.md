# Certified Lower Bound for the 1D Basic Contact Process Critical Rate

## Claimed Enclosure

$$\lambda_c \in \left[\frac{319}{200},\; \frac{971}{500}\right] = [1.595,\; 1.942].$$

- **Lower bound ($\lambda_c \ge 319/200 = 1.595$):** Certified rigorously by `run.py` via a width-$W = 40$ filled-left-tail right-edge supermartingale potential represented as an exact dyadic Matrix Product State (MPS), verified across all $2^{39} = 549{,}755{,}813{,}888$ states using zero-truncation exact drift MPS algebra, 40-digit `mpmath.iv` shift contractions, Gershgorin-certified outer-ellipsoid induction, and outward-rounded branch-and-bound. This improves the published rigorous lower bound $1.5517$ (Sudbury 2001) by $+0.0433$ and the earlier Ziezold–Grillenberger (1988) bound $1.539$ by $+0.056$.
- **Upper bound ($\lambda_c \le 971/500 = 1.942$):** Refereed theorem of Liggett (*Improved upper bounds for the contact process critical value*, Ann. Probab. 23, 1995), explicitly permitted by the problem specification for one-sided lower-bound claims.

---

## 1. Reduction to a Finite-State Supermartingale Inequality

Consider the basic one-dimensional contact process $A_t \subset \mathbb{Z}$ started from $A_0 = \{0\}$, where each infected site recovers at rate $1$ and each healthy site is infected at rate $\lambda$ per occupied nearest neighbor.

### Step 1.1: Half-Line Coupling and Right-Edge Speed
Let $\xi_t \subset \mathbb{Z}$ be the basic contact process started from the half-line $\xi_0 = (-\infty, 0] \cap \mathbb{Z}$ under the standard Harris graphical construction (Harris 1974; Liggett 1985, Ch. VI). By attractiveness, $A_t \subseteq \xi_t$ for all $t \ge 0$, so $\sup A_t \le r_t := \sup \xi_t$ almost surely. By Liggett (1985, Ch. VI, Theorems 2.19 and 2.27), the asymptotic right-edge speed
$$\alpha(\lambda) := \lim_{t \to \infty} \frac{r_t}{t}$$
exists almost surely and satisfies: if $\alpha(\lambda) < 0$, then $r_t \to -\infty$ (and by symmetry $\inf A_t \ge l_t \to +\infty$) almost surely, forcing $A_t = \emptyset$ for all sufficiently large $t$ almost surely, i.e., $\rho(\lambda) = 0$ and therefore $\lambda \le \lambda_c$.

### Step 1.2: Width-$W$ Filled-Left-Tail Dominating Process
Fix an integer width $W \ge 2$ (here $W = 40$, $N = W - 1 = 39$). Following Ziezold & Grillenberger (1988) and Sudbury (2001), define the coupled dominating process $\tilde{\xi}_t \subset \mathbb{Z}$ started from $\tilde{\xi}_0 = (-\infty, 0] \cap \mathbb{Z}$ using the same Poisson recovery and infection clocks as $\xi_t$, except that at every instant all sites strictly to the left of $\tilde{r}_t - N$ (where $\tilde{r}_t := \sup \tilde{\xi}_t$) are permanently forced to be occupied (`1`). Because adding infected sites only increases birth rates and never accelerates recoveries, monotonicity of the Harris coupling preserves $\xi_t \subseteq \tilde{\xi}_t$ and hence $r_t \le \tilde{r}_t$ for all $t \ge 0$ almost surely.

Viewed relative to its rightmost occupied site $\tilde{r}_t$, the occupancy pattern
$$w_t = (w_{t,1}, \dots, w_{t,N}) \in \{0, 1\}^N, \qquad w_{t,j} := \mathbf{1}\{\tilde{r}_t - j \in \tilde{\xi}_t\},$$
is an irreducible finite-state continuous-time Markov chain on $2^N$ states (with $w_0 \equiv 1$ at $\tilde{r}_t$ and $w_j \equiv 1$ for all $j \ge W$). Its transitions from state $w \in \{0,1\}^N$ are:
1. **Right-edge birth at $\tilde{r}_t + 1$** (rate $\lambda$): $\Delta \tilde{r} = +1$ and $w \mapsto w_{\mathrm{bir}} := (1, w_1, \dots, w_{N-1})$.
2. **Right-edge recovery at $\tilde{r}_t$** (rate $1$): let $k^*(w) := \min(\{j \in \{1,\dots,N\} : w_j = 1\} \cup \{W\}) \in \{1, \dots, W\}$. Then $\Delta \tilde{r} = -k^*(w)$ and $w \mapsto w_{\mathrm{dth}} := (w_{k^*+1}, \dots, w_N, 1, \dots, 1)$ (padded on the right with $\min(k^*, N)$ ones from the permanently filled left tail).
3. **Interior site flip at site $j \in \{1, \dots, N\}$**: $\Delta \tilde{r} = 0$, $w \mapsto w \oplus e_j$, at rate $r_j(w) = 1$ if $w_j = 1$ and $r_j(w) = \lambda(w_{j-1} + w_{j+1})$ if $w_j = 0$ (with boundary values $w_0 = 1$ and $w_{N+1} = 1$).

### Step 1.3: Foster–Lyapunov / Supermartingale Extinction Criterion
Let $Q$ denote the generator of $w_t$ on $\{0, 1\}^N$, and let $d(w) := \lambda - k^*(w)$ be the instantaneous expected drift of $\tilde{r}_t$ in state $w$. For any function $H : \{0, 1\}^N \to \mathbb{R}$, the corrected instantaneous drift is
$$(\mathcal{L}_\lambda(r + H))(w) := d(w) + (Q H)(w) = (\lambda - k^*(w)) + \lambda\bigl(H(w_{\mathrm{bir}}) - H(w)\bigr) + \bigl(H(w_{\mathrm{dth}}) - H(w)\bigr) + \sum_{j=1}^N r_j(w)\bigl(H(w \oplus e_j) - H(w)\bigr).$$
Because $w_t$ is finite-state and irreducible with unique stationary distribution $\pi_W$ satisfying $\sum_w \pi_W(w)(Q H)(w) = 0$, the ergodic theorem gives
$$\alpha(\lambda) \le \tilde{\alpha}_W(\lambda) := \lim_{t \to \infty} \frac{\tilde{r}_t}{t} = \sum_{w \in \{0,1\}^N} \pi_W(w)\, d(w) = \sum_{w \in \{0,1\}^N} \pi_W(w)\, (\mathcal{L}_\lambda(r + H))(w) \quad \text{a.s.}$$
Consequently, if
$$\max_{w \in \{0, 1\}^N} (\mathcal{L}_\lambda(r + H))(w) < 0,$$
then $\alpha(\lambda) \le \tilde{\alpha}_W(\lambda) < 0$, which proves rigorously that $\rho(\lambda) = 0$ and $\lambda_c \ge \lambda$.

---

## 2. Exact Zero-Truncation MPS Representation and Rigorous Verification

The state space for $W = 40$ has $2^{39} = 549{,}755{,}813{,}888$ configurations, making explicit enumeration infeasible. Instead, we represent the potential $H$ compactly as a bond-dimension-$\chi = 20$ Matrix Product State with exact dyadic-rational cores:
$$H(w_1, \dots, w_N) = \prod_{i=0}^{N-1} H^{(i)}_{w_{i+1}}, \qquad H^{(i)} = 2^{-s_i} C^{(i)}, \quad C^{(i)} \in \mathbb{Z}^{r_i \times 2 \times r_{i+1}}$$
where every integer entry satisfies $|C^{(i)}| < 2^{30}$ (hence every $H^{(i)}$ is represented bit-for-bit identically in IEEE-754 `float64` with zero quantization error).

### Step 2.1: Sector Decomposition and Zero-Truncation Exact Drift MPS
Partition $\{0, 1\}^N = \bigsqcup_{k^*=1}^{W} S_{k^*}$, where $S_{k^*}$ fixes $w_1 = \dots = w_{k^*-1} = 0$ and (for $k^* \le N$) $w_{k^*} = 1$. On each sector $S_{k^*}$, the corrected drift $(\mathcal{L}_\lambda(r + H))(w)$ is written **with zero SVD truncation** as an exact direct-sum MPS of bond dimension $\le 6\chi + 1 = 121$ combining four exact MPS terms:
1. Constant drift $(\lambda - k^*) \cdot 1$ (bond dimension $1$).
2. Birth shift $\lambda H(1, w_1, \dots, w_{N-1})$ (bond dimension $\chi$): the single site-$0$ contraction $\lambda H^{(0)}_1 H^{(1)}$ is evaluated in 40-digit `mpmath.iv` interval arithmetic.
3. Death shift $H(w_{k^*+1}, \dots, w_N, 1, \dots, 1)$ (bond dimension $\chi$): the tail contraction $H^{(N-k^*)}_1 \cdots H^{(N-1)}_1$ and its product with $H^{(N-k^*-1)}$ are evaluated in 40-digit `mpmath.iv`.
4. Absorbed interior generator $(Q_{\mathrm{int}} - (\lambda + 1)I) H$ (bond dimension $4\chi$): represented exactly by a 4-wire Matrix Product Operator $W_{\mathrm{int}}$ with exact power-of-2 Jordan similarity $S = \operatorname{diag}(1, 2^{-4}, 2^{-4}, 2^{-8})$ (undone by multiplying the final site by $2^8 = 256$), which is bit-exact in binary64 and keeps every interior core norm $\|M^{(i)}_b\|_2 \le 1.01$.

Every core is stored as a rigorous entrywise interval matrix $[M^{(i)}_b] = (M^{(i)}_{b,m}, M^{(i)}_{b,r})$ enclosing the exact rational MPS tensors.

### Step 2.2: Rigorous Outer-Ellipsoid Induction
Fix exact tail depth $i_{\mathrm{base}} = \min(N, \max(k^*, N - 7))$. For every depth $i \in \{0, \dots, i_{\mathrm{base}}\}$, `run.py` constructs and **rigorously certifies** a center vector $\bar{R}_i \in \mathbb{R}^{d_i}$ and a bit-symmetric positive definite matrix $P_i \in \mathbb{R}^{d_i \times d_i}$ satisfying the inductive invariant:
$$\forall w_{i \dots N-1} \in S_{k^*}:\qquad \bigl(R_i(w) - \bar{R}_i\bigr)\bigl(R_i(w) - \bar{R}_i\bigr)^T \preceq P_i,$$
where $R_i(w) := \prod_{j=i}^{N-1} M^{(j)}_{w_j,\mathrm{exact}} \in \mathbb{R}^{d_i}$ is the exact suffix vector.

- **SPD Certification (`certify_spd_gershgorin`):** Given any bit-symmetric matrix $S$ and an untrusted approximate inverse Cholesky factor $Z$, `run.py` encloses $C = Z S Z^T$ using Higham (2002, Theorem 3.1) entrywise matrix-multiplication bounds $|\operatorname{fl}(AB) - AB| \le \gamma_k |A||B| + k\eta$ (with unit roundoff $u = 2^{-53}$, conservative multiplier $1.1 k u > \gamma_k/(1-\gamma_k)$, safety factor $1 + 10^{-10}$, and underflow floor $10^{-290}$) and verifies strict Gershgorin positivity $\min_r \bigl(C_{rr,\mathrm{lo}} - \sum_{c \ne r} |C_{rc}|_{\mathrm{hi}}\bigr) \ge \lambda_{\min} > 0$. This simultaneously proves $Z$ is nonsingular and $Z S Z^T \succeq \lambda_{\min} I \implies S \succ 0$ and $S^{-1} \preceq \lambda_{\min}^{-1} Z^T Z$.
- **Base Case ($i = i_{\mathrm{base}}$):** All $\le 2^7 = 128$ exact suffix vectors $v_s = \hat{v}_s + \delta_s$ are enumerated with rigorous interval radii $|\delta_s| \le r_s$. Writing $\hat{d}_s = \hat{v}_s - \bar{R}_{i_{\mathrm{base}}}$, `run.py` certifies $Z_b P_{b,0} Z_b^T \succeq \lambda_{\min} I$ and $\|Z_b \hat{d}_s\|_2^2 / \lambda_{\min} \le 1$ for every $s$, proving $\hat{d}_s \hat{d}_s^T \preceq P_{b,0}$. Tail uncertainty $\delta_s$ is absorbed via Cauchy–Schwarz $(\hat{d}_s + \delta_s)(\hat{d}_s + \delta_s)^T \preceq w_p \hat{d}_s \hat{d}_s^T + w_d \delta_s \delta_s^T$ (with $1/w_p + 1/w_d \le 1$) and exact weighted AM–GM diagonal bounds $\delta_s \delta_s^T \preceq \operatorname{diag}(d_{\delta,\max})$, followed by an explicit Gershgorin SPD certificate that $P_{i_{\mathrm{base}}} \succ w_p P_{b,0} + w_d \operatorname{diag}(d_{\delta,\max})$ accounting for all rounding errors.
- **Inductive Step ($i + 1 \to i$):** For each allowed bit $b \in \mathcal{B}_i$, let $c_b = M_{b,\mathrm{exact}}\bar{R}_{i+1} - \bar{R}_i$. By Cauchy–Schwarz with $w_c = (1 + t_b)(1 + 4u)$ and $w_q = (1 + 1/t_b)(1 + 4u)$ ($1/w_c + 1/w_q \le 1$),
  $$(R_i - \bar{R}_i)(R_i - \bar{R}_i)^T \preceq w_c c_b c_b^T + w_q M_{b,\mathrm{exact}} P_{i+1} M_{b,\mathrm{exact}}^T.$$
  Every floating-point rounding and interval-core perturbation in $w_c c_b c_b^T + w_q M_b P_{i+1} M_b^T$ is bounded entrywise by a symmetric nonnegative matrix $\Delta_b$, then dominated in PSD order by the exact weighted AM–GM diagonal bound $\operatorname{diag}(d_b)$ (since $|x_r||x_c| \le \frac{1}{2}(\frac{w_c}{w_r}x_r^2 + \frac{w_r}{w_c}x_c^2)$ for any positive vector $w > 0$). Finally, `certify_spd_gershgorin` verifies $P_i - \widehat{A}_b - \operatorname{diag}(d_b) - \operatorname{diag}(d_{\mathrm{sub}}) \succ 0$ for every allowed bit $b \in \mathcal{B}_i$. (The heuristic candidate $P_{\mathrm{raw}}$ is constructed via an adjoint-weighted commuting PSD-join, which is untrusted and plays no role in soundness.)

### Step 2.3: Outward-Rounded Euclidean-Ball Branch-and-Bound
For each sector $S_{k^*}$, `run.py` runs depth-first branch-and-bound from $i = 0$ tracking a midpoint prefix vector $L_m$ and a rigorous Euclidean error radius $\varepsilon_L \ge \|L_{\mathrm{exact}} - L_m\|_2$. Using certified spectral-norm upper bounds $\sigma_{i,b} \ge \|M^{(i)}_{b,m}\|_2$ (each proved via Gershgorin SPD on $\sigma^2 I - M M^T \succ 0$), $\varepsilon_L$ updates rigorously without entrywise wrapping. At every node $(i, L_m, \varepsilon_L)$, Cauchy–Schwarz and the ellipsoid invariant give
$$L_{\mathrm{exact}} \cdot R_i(w) \le L_{\mathrm{exact}} \cdot \bar{R}_i + \sqrt{L_{\mathrm{exact}}^T P_i L_{\mathrm{exact}}} \le \mathrm{mean}_{\mathrm{hi}} + \sqrt{(L_m^T P_i L_m)_{\mathrm{hi}}} + \varepsilon_L \sqrt{(\|P_i\|_2)_{\mathrm{hi}}}.$$
Any branch whose outward-rounded upper bound is strictly negative is pruned, certifying all $2^{\text{remaining}}$ configurations beneath it at once; any branch reaching $i_{\mathrm{base}}$ is checked directly against all $\le 128$ exact interval tail vectors.

---

## 3. Observed Verification Output (1 Core)

On a single core (`OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1`):
- Total states certified: $2^{39} = 549{,}755{,}813{,}888$ across all $k^* = 1 \dots 40$.
- Total branch-and-bound nodes: `17,018` (a $3.2 \times 10^7\times$ compression over brute force).
- Worst certified upper bound across all states: `worst_ub = -3.249213e-06 < 0`.
- Rigorous SPD certificates passed: `1,891` (`min_gersh = 0.187342 > 0`); worst prefix Euclidean error `max_eps_L = 1.43e-11`.
- Wall time / memory: `6.08 s` real, `108.2 MiB` peak RSS.

---

## 4. Tools, Model, and References

- **Offline search:** Closed-loop Krylov-$\varphi_1$ full-space MPS-MPO Poisson solver (`numpy`, `scipy`) used offline to discover the bond-dimension-20 potential $H$; `run.py` itself is 100% self-contained using only Python 3.12 standard library, `numpy`, and `mpmath`.
- **Agent / Model:** Antigravity (`gemini-3.1-pro-preview`).
- **References:**
  - T. E. Harris, *Contact interactions on a lattice*, Ann. Probab. 2 (1974), 969–988.
  - T. M. Liggett, *Interacting Particle Systems*, Springer (1985), Chapter VI.
  - H. Ziezold and C. Grillenberger, *On the critical infection rate of the one-dimensional basic contact process: numerical results*, J. Appl. Probab. 25 (1988), 1–8.
  - T. M. Liggett, *Improved upper bounds for the contact process critical value*, Ann. Probab. 23 (1995), 697–723.
  - A. Sudbury, *Rigorous lower bounds for the critical infection rate in the diffusive contact process*, J. Appl. Probab. 38 (2001), 1074–1078.
  - N. J. Higham, *Accuracy and Stability of Numerical Algorithms* (2nd ed.), SIAM (2002), Theorem 3.1.

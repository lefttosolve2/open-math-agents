# Certified Upper Bound $\lambda_c \le 86369/50000 = 1.727380$ for the 1D Contact Process

## Result

This certificate proves rigorously in exact integer arithmetic that the critical infection rate of the basic one-dimensional nearest-neighbour contact process on $\mathbb{Z}$ (recovery rate $1$, infection rate $\lambda > 0$ per occupied neighbour) satisfies
$$\lambda_c \le \frac{86369}{50000} = 1.727380,$$
together with the explicit survival probability lower bound from a single infected site at $\lambda = 86369/50000$:
$$\rho\!\left(\frac{86369}{50000}\right) \ge 1 - H(\{0\}) = \frac{42908270183958553251035282914822202128493485071}{125000000000000000000000000000000000000000000000} > 0.343266 > 0.$$

This improves Liggett's published rigorous upper bound $\lambda_c \le 1.942$ (*Ann. Probab.* 23 (1995), 613–636) by $0.21462$, eliminating $73.2\%$ of the remaining upper gap to the numerical threshold $\lambda_c \approx 1.6489$. Because `run.py` certifies only the upper endpoint, it outputs the exact rational enclosure `["15517/10000", "86369/50000"]` using Sudbury's published lower bound $1.5517 = 15517/10000$ (*J. Appl. Probab.* 38, 2001) as permitted by the problem contract, matching `claim.json` identically.

---

## Finite Criterion and Complete Proof

Let $(A_t)_{t \ge 0}$ denote the basic one-dimensional contact process on finite subsets $A_t \subset \mathbb{Z}$ starting from $A_0 = \{0\}$, with infinitesimal generator
$$(\mathcal{L}_\lambda H)(A) = \sum_{x \in A} \big(H(A \setminus \{x\}) - H(A)\big) + \lambda \sum_{x \notin A} \deg_A(x)\,\big(H(A \cup \{x\}) - H(A)\big),$$
where $\deg_A(x) = |\{y \in A : |x - y| = 1\}| \in \{0, 1, 2\}$.

### 1. Continuous-Time Supermartingale Survival Criterion

Suppose $H : \mathcal{F} \to [0, 1]$ on finite configurations $A \subset \mathbb{Z}$ satisfies:

1. $H(\varnothing) = 1$,
2. $0 \le H(\{0\}) < 1$,
3. $0 \le H(A) \le 1$ for every finite $A \subset \mathbb{Z}$, and
4. $(\mathcal{L}_\lambda H)(A) \le 0$ for every finite $A \subset \mathbb{Z}$.

Then $M_t := H(A_t)$ ($t \ge 0$) is a bounded nonnegative supermartingale with respect to the natural filtration of $(A_t)_{t \ge 0}$. Because $\varnothing$ is absorbing with $H(\varnothing) = 1$, for every $t \ge 0$ we have
$$\mathbb{P}_\lambda(A_t = \varnothing) \le \mathbb{E}_\lambda[H(A_t)] \le \mathbb{E}_\lambda[H(A_0)] = H(\{0\}) < 1.$$
Letting $t \to \infty$ gives $\mathbb{P}_\lambda(\exists t \ge 0 : A_t = \varnothing) \le H(\{0\}) < 1$. Hence $\rho(\lambda) \ge 1 - H(\{0\}) > 0$ and $\lambda_c \le \lambda$.

### 2. Finite-Bandwidth Matrix-Product Potential $H(A)$

Identify any finite set $A \subset \mathbb{Z}$ with a binary word $w = (w_1, \dots, w_N) \in \{0, 1\}^N$ padded on both sides by zeros. Using $L = 3$-site windows $e_k(w) = 4 w_{k-1} + 2 w_k + w_{k+1} \in \{0, \dots, 7\}$, the certificate defines exact integer banded operators $K_e$ (half-bandwidth $b = 3$) and $P_e$ (half-bandwidth $p = b + 1 = 4$, scale $S = D^2$ with $D = 10^8$) on $\ell_1(\mathbb{Z}_{\ge 0})$ inside `operators(f, x, D, n)` (lines 287–313):
$$P_e(i, j) = D^2 \mathbf{1}_{i=j} - (r_i + r_{i+1}) K_e(i, j) + r_i K_e(i-1, j) + r_{i+1} K_e(i+1, j),$$
with $K_e(-1, j) = 0$, positive conductances $r_i = x_{0, \min(i, U)} > 0$ ($U = M + 1 = 13$, $r_0 \le D$), and symmetric common Toeplitz bulk tail for $\min(i, j) \ge U$.

Summing column $j$ of $P_e$ over $i \ge 0$ telescopes every interior term $i \ge 1$ identically to zero, leaving the exact boundary-loss identity checked by `check_kernel` (lines 438–444):
$$\sum_{i \ge 0} P_e(i, j) = D^2 - r_0 K_e(0, j), \qquad K_e(0, j) \ge 0, \qquad K_0(0, \cdot) \equiv 0.$$
Every entry of $P_e$ is verified nonnegative (line 431) and every column sum lies in $[0, D^2]$, with exact vacuum preservation $P_0^\top e_0 = D^2 e_0$ (line 449). Defining
$$H(w) := \frac{1}{D^{2(|w| + L - 1)}} \, \mathbf{1}^\top \Big(\prod_{k} P_{e_k(w)}^\top\Big) e_0$$
(scanning across the zero-padded word $w$, with product applied right-to-left via `pt[e] = transpose(P[e])`) is therefore invariant under zero-padding, satisfies $H(\varnothing) = 1$, $0 \le H(A) \le 1$ for every finite $A$, and strictly satisfies $H(\{0\}) = \mathbf{1}^\top P_1^\top P_2^\top P_4^\top e_0 / D^6 < 1$ (verified in exact integers at lines 450–453).

### 3. Gauge-Telescoped Local Generator Identity ($\mathcal{L}_\lambda H \le 0$)

Flipping a single site $w_k$ (center bit $s \in \{0, 1\}$, neighbour count $n_b \in \{0, 1, 2\}$) inside its $(2L - 1) = 5$-bit local context $c = (w_{k-2}, w_{k-1}, w_k, w_{k+1}, w_{k+2}) \in \{0, \dots, 31\}$ modifies exactly $L = 3$ consecutive $L$-bit windows $\mathrm{factors}(c) = (e_0, e_1, e_2)$. Using the column-mass telescoping identity $\mathbf{1}^\top P_e^\top = \mathbf{1}^\top S - r_0 K_e(0, \cdot)$, the exact generator difference across the $3$-factor block is represented by the finite-bandwidth operator
$$H_c := \mathrm{full\_suffix}(\mathrm{factors}(c \mid \mathrm{center})) - \mathrm{full\_suffix}(\mathrm{factors}(c \ \& \ \sim\!\mathrm{center})),$$
where $\mathrm{full\_suffix}(e_0, e_1, e_2) = K_{e_0} P_{e_1} P_{e_2} + S K_{e_1} P_{e_2} + S^2 K_{e_2}$ (lines 695–718).

Introduce exact integer bilinear gauge matrices $Y_f$ (`gauges`, lines 316–330) indexed by the $(2L - 2) = 4$-bit faces $f \in \{0, \dots, 15\}$, with half-bandwidth $w = 8$, core height $G = 12$, common bulk tail for $\min(i, j) \ge G$, and exact empty-face boundary condition $Y_0(0, \cdot) = Y_0(\cdot, 0) = 0$ (enforced at line 834). Scaling $Y_f$ by $E = 10^{10}$ and summing across all sites $k \in \mathbb{Z}$ telescopes the adjacent face terms $Y_{c \gg 1} P_{e_{L-1}} - P_{e_0}^\top Y_{c \& 15}$ to zero at the zero-padded boundaries of every finite configuration $w$. Thus, up to a positive constant scalar,
$$-(\mathcal{L}_\lambda H)(w) = \sum_{k \in \mathbb{Z}} u_k^\top R_{c_k}\, v_{k+1},$$
where $u_k, v_{k+1} \in \mathbb{Z}_{\ge 0}^{\mathbb{Z}_{\ge 0}}$ are the nonnegative prefix/suffix vectors produced by the transfer matrices $P_e \ge 0$, and for each $5$-bit context $c \in \{0, \dots, 31\}$ the exact integer local residual matrix (lines 723–729) is
$$R_c = (q_n D S^{L-2})\big(Y_{c \gg 1} P_{e_{L-1}} - P_{e_0}^\top Y_{c \& 15}\big) - E\big(s q_n - (1 - s) n_b p_n\big) H_c,$$
with $\lambda = p_n / q_n = 86369 / 50000$.

### 4. Exact Tail Vanishing and Entrywise Nonnegativity (`cone = raw`)

1. **Infinite-Dimensional Tail Vanishing:** Because every $P_e$, $K_e$, and $Y_f$ coincides with its context-independent symmetric bulk Toeplitz tail whenever $\min(i, j) \ge T = 20 \ge G + w = 20$ (and $T > U = 13$), the matrix products in $R_c$ are evaluated in `residual_check` (lines 601–755) via exact bit-packed arbitrary-precision integers (with radix $2^{\mathrm{bits}}$ strictly exceeding $2\,\mathrm{bound} + 1$, preventing any carry overlap) across all rows $0 \le i < \mathrm{stop}$, where $\mathrm{stop} = T + H_{\mathrm{BIG}} + B = 20 + 60 + 12 = 92$ inside the $n = 106$ padded truncation (covering the entire $[T, T + H_{\mathrm{BIG}})$ bulk overlap window). Every entry of $R_c$ with $\min(i, j) \ge T$ is verified identically zero (lines 735–745), proving that $R_c$ vanishes identically outside the finite square $\{0, \dots, T + B - 1\}^2$ on all of $\mathbb{Z}_{\ge 0}^2$.
2. **Global Nonnegativity (`cone = raw`):** This certificate uses the unconditional `raw` cone (`mode = 0`), meaning `check_raw` (lines 593–597) verifies **every single entry** $R_c(i, j) \ge 0$ for all $32$ contexts $c$ and all $i, j \ge 0$. Because $P_e \ge 0$ entrywise and $e_0 \ge 0$, every reachable vector $u_k, v_{k+1}$ has nonnegative entries, so $u_k^\top R_{c_k} v_{k+1} \ge 0$ term-by-term. Therefore $(\mathcal{L}_\lambda H)(A) \le 0$ for every finite $A \subset \mathbb{Z}$, proving $\lambda_c \le 86369 / 50000 = 1.727380$.

---

## Certificate Parameters & Reproducibility

- **Exact Arithmetic Only:** `run.py` (`45,901` bytes) uses only seven Python 3.12 standard library modules (`argparse`, `base64`, `functools`, `json`, `lzma`, `sys`, `zlib`) with **zero floating-point operations**, **zero `ast.Div` / `ast.FloorDiv`**, and **zero `compile` / `exec` / `ctypes`**. All checks execute in arbitrary-precision exact `int` arithmetic.
- **Certificate Geometry & Scales:** $\lambda = 86369 / 50000 = 1.727380$, $L = 3$, $(M, b, G, w) = (12, 3, 12, 8)$, $T = 20$, $B = 12$, $U = 13$, $p = 4$, $H_{\mathrm{BIG}} = 60$, $D = 10^8$, $E = 10^{10}$, `cone = raw`.
- **Performance:** `python3 -I run.py` verifies the full certificate and prints `["15517/10000", "86369/50000"]` in **`~0.11 s`** and **`~26 MiB` peak RSS** on 1 CPU, well inside the 10-minute / 2 GB sandbox limits.
- **Independent Verification Modes:**
  - `python3 -I run.py --stress` (`~0.5 s`): additionally evaluates the exact integer generator drift $(\mathcal{L}_\lambda H)(A) \le 0$ directly on $2{,}071$ explicit finite configurations (all binary masks $1 \dots 2047$ plus all solid intervals up to width $24$).
  - `python3 -I run.py --selftest` (`~1.8 s`): verifies codec canonical round-trip, context reversal, subcone saturation, and live rejection of rate tightening, kernel, residual, and gauge tampers.

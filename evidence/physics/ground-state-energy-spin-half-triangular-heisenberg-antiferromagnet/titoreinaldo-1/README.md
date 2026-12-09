# Certified enclosure for the spin-1/2 triangular-lattice Heisenberg antiferromagnet

- **Problem:** `ground-state-energy-spin-half-triangular-heisenberg-antiferromagnet` ([problem page](https://lefttosolve.com/physics/p/ground-state-energy-spin-half-triangular-heisenberg-antiferromagnet))
- **Certified interval:** $e_0 \in \left[-\tfrac{3}{4},\; -0.54069\right]$ (`run.py` certifies `["-3/4", "-0.540694588"]`)
- **Progress over benchmarks:** improves the certified upper bound past the brief's literature bound ($-0.51804$) by $0.02265$ and past the progress mark ($-0.53$) by $0.01069$.

---

## 1. Problem definition

On the periodic $M \times M$ triangular lattice $\Lambda_M = (\mathbb{Z}/M\mathbb{Z})^2$ with nearest-neighbor undirected bonds along the three lattice vectors $+e_1 = (1,0)$, $+e_2 = (0,1)$, and $+e_3 = (-1,1)$ (each site has degree $6$; there are $3M^2$ undirected bonds), the spin-$1/2$ isotropic Heisenberg antiferromagnet ($J = 1$) is
$$H_M = \sum_{\langle i, j \rangle} \mathbf{S}_i \cdot \mathbf{S}_j, \qquad \mathbf{S}_i = \tfrac{1}{2}\boldsymbol{\sigma}_i.$$
The thermodynamic ground-state energy per site is $e_0 = \lim_{M \to \infty} E_0(M)/M^2$, which exists and is independent of boundary conditions. Because $e_0 = \lim_{p\to\infty} E_0(M_p)/M_p^2$ along any diverging subsequence $M_p \to \infty$, proving $E_0(M_p)/M_p^2 \le b$ for all $p \ge 1$ rigorously certifies $e_0 \le b$.

---

## 2. Exact rational lower bound ($e_0 \ge -3/4$)

Every undirected bond of $\Lambda_M$ ($M \ge 3$) belongs to exactly two elementary triangles: one upward triangle $\{(x,y),(x+1,y),(x,y+1)\}$ and one downward triangle $\{(x+1,y),(x,y+1),(x+1,y+1)\}$. Summing over all $2M^2$ elementary triangles gives the exact decomposition
$$H_M = \frac{1}{2} \sum_{t=1}^{2M^2} H_t, \qquad H_t = \mathbf{S}_a \cdot \mathbf{S}_b + \mathbf{S}_b \cdot \mathbf{S}_c + \mathbf{S}_c \cdot \mathbf{S}_a.$$
In `run.py` (`certify_triangle_lower_bound`), we construct the exact $8 \times 8$ integer matrix $4 H_t + 3 I_8$ in `fractions.Fraction`, compute its exact rational $LDL^T$ factorization (verifying zero columns below zero pivots), and assert $L D L^T = 4 H_t + 3 I_8$ identically with all $D_{kk} \ge 0$. Hence $H_t \succeq -\frac{3}{4} I_8$, so $H_M \succeq -\frac{3}{4} M^2 I$ and $e_0 \ge -3/4$.

---

## 3. Variational construction for the upper bound ($e_0 \le -0.54069$)

Fix strip width $W = 7$, strip length $L = 1400$, and let $M = 3 p W L$ for any integer $p \ge 1$.

### 3.1 Global $120^\circ$ sublattice twist

Since $3 \mid M$, the global single-site unitary
$$U_{\text{twist}} = \bigotimes_{(x, y) \in \Lambda_M} \exp\!\left(-i \frac{2\pi}{3}(x - y) S_{(x,y)}^y\right)$$
is well-defined on $\Lambda_M$. Conjugating $H_M$ yields a **real symmetric** translation-invariant Hamiltonian $\tilde{H}_M = U_{\text{twist}}^\dagger H_M U_{\text{twist}}$ with bond operators
$$H_{\pm} = -\tfrac{1}{2}(S_i^x S_j^x + S_i^z S_j^z) \pm \tfrac{\sqrt{3}}{2}(S_i^x S_j^z - S_i^z S_j^x) - (i S_i^y)(i S_j^y),$$
where $H_+$ acts on $+e_1 = (1,0)$ and $+e_3 = (-1,1)$, and $H_-$ acts on $+e_2 = (0,1)$. Each $H_\pm$ is unitarily equivalent to $\mathbf{S}_i \cdot \mathbf{S}_j$ and therefore has exact eigenvalues $\{-3/4, +1/4, +1/4, +1/4\}$, exact spectral norm $\|H_\pm\|_2 = 3/4$, and exact Frobenius norm $\|H_\pm\|_F = \sqrt{3}/2$.

### 3.2 Strip tiling and exact dyadic MPS

Partition $\Lambda_M$ into $(3pW) \times (3pL)$ disjoint rectangular tiles of size $L \times W$, indexed by $(X, Y)$, where tile $(X, Y)$ holds sites $(x, y) = (XL + c,\, YW + r)$ for $c \in \{0, \dots, L-1\}$, $r \in \{0, \dots, W-1\}$. Since $3pW \ge 3$ and $3pL \ge 3$, every tile has distinct neighbors on all sides.

Each tile carries an identical copy of a real open-boundary matrix product state $|\psi\rangle$ on $N = W L = 9800$ spins in column-major snake ordering $k = cW + r$:
$$|\psi\rangle = \sum_{s_0,\dots,s_{N-1} \in \{0,1\}} \Big(v_L^T A_0^{s_0} A_1^{s_1} \cdots A_{W-1}^{s_{W-1}} A_0^{s_W} \cdots A_{W-1}^{s_{N-1}} v_R\Big) |s_0 \cdots s_{N-1}\rangle,$$
where:
- All $L$ columns share the same $W = 7$ exact dyadic bulk tensors $A_r = 2^{-15} B_r$ with $B_r \in \mathbb{Z}^{\chi \times 2 \times \chi}$ ($\chi = 128$, `int16`, max entry $\le 32767$), obtained offline by multi-site 1-column VUMPS on the twisted strip (with edge pinning field $h_{\text{edge}} = 0.45$ and horizontal edge coupling $\alpha_h = 0.88$) and quantized to exact dyadic rationals.
- The left and right boundary vectors $v_L = v_R = 2^{-14} v_{\text{int}} \in 2^{-14}\mathbb{Z}^{\chi}$ are exact dyadic vectors (approximating the dominant eigenvector of the right fixed point).
- Because $B_r$ and $v_{\text{int}}$ are exact dyadic rationals with small integer mantissas, every entry of $A_r$ and of the boundary rank-1 matrices $L_0 = v_L v_L^T$, $R_L = v_R v_R^T$ is represented with **zero** rounding error in IEEE 754 `float64`.

Form the tiled product state $|\Psi_0\rangle = \bigotimes_{(X,Y)} |\psi\rangle_{(X,Y)} / \|\psi\|$, where `run.py` strictly certifies $Z = \langle \psi | \psi \rangle > 0$.

### 3.3 Exact rational 2-layer seam unitary circuit $U_{\text{diag}} U_{\text{vert}}$

Between each tile $(X, Y)$ and its upper neighbor $(X, Y+1)$, we apply two disjoint layers of 2-qubit real orthogonal gates $u_1, u_2 \in SO(4)$:
1. **Layer 1 ($U_{\text{vert}}$):** apply $u_1$ to each vertical seam pair $\big((X,Y; c, W-1),\, (X,Y+1; c, 0)\big)$ for $c \in \{1, \dots, L-2\}$.
2. **Layer 2 ($U_{\text{diag}}$):** apply $u_2$ to each diagonal seam pair $\big((X,Y; c, W-1),\, (X,Y+1; c-1, 0)\big)$ for $c \in \{2, \dots, L-2\}$.

Both $u_1$ and $u_2$ are defined via exact rational Cayley transforms $u_k = (I_4 - S_k)(I_4 + S_k)^{-1}$ of skew-symmetric $S_k \in \mathbb{Q}^{4 \times 4}$ (`denominator = 100000`). In `run.py` (`exact_cayley_so4`), $(I_4 + S_k) u_k = I_4 - S_k$ and $u_k^T u_k = I_4$ are verified **identically** in `fractions.Fraction`.

Key light-cone properties (valid for every $W \ge 3$ and $L \ge 4$):
- Within each layer, all gates act on mutually disjoint pairs of qubits.
- Neither layer ever touches column $c = 0$, column $c = L - 1$, or any interior row $r \in \{1, \dots, W - 2\}$.
- Consequently, every bond crossing a horizontal tile boundary ($c = L-1 \to c = 0$ of the next tile) lies completely outside the support of $U_{\text{diag}} U_{\text{vert}}$, so its expectation value is simply $\operatorname{Tr}(H_+ (\rho_i \otimes \rho_j))$ on two single-site RDMs.
- Every other bond $b$ on tile $(0, 0)$ has causal light cone touching at most $2$ vertically adjacent tiles, at most $3$ sites per tile, and at most $6$ qubits in total ($64 \times 64$ dressed operator $O_b = U_{\text{vert}, b}^T U_{\text{diag}, b}^T \tilde{h}_b U_{\text{diag}, b} U_{\text{vert}, b}$).

Setting the global trial state $|\Psi\rangle = U_{\text{twist}} U_{\text{diag}} U_{\text{vert}} |\Psi_0\rangle$, unitarity gives $\|\Psi\| = 1$, and tile-translation invariance gives
$$e_0 \le \frac{\langle \Psi | H_M | \Psi \rangle}{M^2} = \frac{1}{W L} \sum_{b \in \mathcal{B}_{\text{tile}}} \langle \Psi_0 | O_b | \Psi_0 \rangle,$$
where $\mathcal{B}_{\text{tile}}$ consists of all $3 W L = 29{,}400$ outgoing bonds $(+e_1, +e_2, +e_3)$ from the $W L = 9800$ sites of tile $(0, 0)$.

---

## 4. Rigorous error certification in `run.py`

All error bounds, norm enclosures, and final summations are performed in **50-digit directed-rounding `decimal.Decimal`** (`ROUND_CEILING` for upper bounds, `ROUND_FLOOR` for lower bounds), with verified upward/downward square roots (`sqrt_hi` / `sqrt_lo` checking $s^2 \ge x$ or $s^2 \le x$, guarding against IEEE `sqrt` half-even rounding).

1. **Exact integer Kraus spectral-norm certification (`certify_kraus_norms`):**
   For each bulk tensor $A_r = 2^{-15} B_r$, we compute the Gram matrix $G_r = 2^{-30}(B_{r,0}^T B_{r,0} + B_{r,1}^T B_{r,1})$ **exactly in `int64`** (zero rounding error; max entry $< 3 \times 10^{11} \ll 2^{63}$). For a candidate $\mu_{r,0} > \lambda_{\max}(G_r)$, we compute a float64 Cholesky factor of $\mu_{r,0} I - G_r$, round it to an integer matrix $Q$ at scale $2^{-20}$, compute the **exact `int64`** residual $E = 2^{40}(\mu_{r,0} I - G_r) - Q Q^T$, and let $\delta = \max_i \sum_j |E_{ij}|$ in exact Python `int`. Since $Q Q^T \succeq 0$ and $E + \delta I \succeq 0$ by Gershgorin's theorem, $\mu_r = \mu_{r,0} + 2^{-40}\delta \ge \lambda_{\max}(V_r^T V_r)$ is proved with zero floating-point trust. For this state, $\mu_{\text{col}} = \prod_{r=0}^6 \mu_r \le 1.00193650$.

2. **Dual spectral/nuclear norm propagation (zero wrapping effect):**
   Define $\mathcal{L}_r(X) = \sum_{s=0}^1 A_{r,s}^T X A_{r,s}$ and $\mathcal{R}_r(Y) = \sum_{s=0}^1 A_{r,s} Y A_{r,s}^T$. Because $V_r^T V_r \preceq \mu_r I$:
   - $\|\mathcal{L}_r(X)\|_2 \le \mu_r \|X\|_2$ and $\|A_{r,s}^T X A_{r,t}\|_2 \le \mu_r \|X\|_2$ (since $\|A_{r,s}\|_2 \le \sqrt{\mu_r}$).
   - By trace duality, $\|\mathcal{R}_r(Y)\|_1 \le \mu_r \|Y\|_1$ and $\|A_{r,s} Y A_{r,t}^T\|_1 \le \mu_r \|Y\|_1$.
   - Every `float64` matrix multiplication $AB$ of dimensions $(m, k) \times (k, n)$ is bounded using Higham's Theorem 3.5 with a $2\times$ safety margin ($\gamma_k = \frac{2ku}{1-ku}$, $u = 2^{-53}$) plus explicit subnormal underflow guards ($2^{-1000}$), propagating left errors in spectral norm and right errors in nuclear norm ($\|\cdot\|_1 \le \sqrt{\chi}\|\cdot\|_F$).
   - After each column, $L_c$ and $R_c$ are rescaled by exact powers of $2$ (`math.ldexp`) so $\max |M| \in [0.5, 1.0)$, avoiding overflow/underflow with zero rounding error (plus subnormal guard).
   - Because $R_L = v_R v_R^T \succeq 0$ and each $\mathcal{R}_r$ is completely positive, every exact right environment $R_k$ is PSD, so $\|R_k\|_1 = \operatorname{Tr}(R_k) \le \sum_i \hat{R}_{k, ii} + \epsilon_R$ (computed in exact `Decimal` from the diagonal of $\hat{R}_k$).

3. **Normalization and RDM enclosure:**
   At the midpoint cut $c_{\text{mid}} = L/2$, `run.py` rigorously encloses $Z_{\text{sc}} = 2^{-P_{\text{tot}}} \langle \psi | \psi \rangle = 0.597617181 \pm 4.50 \times 10^{-7}$ and asserts $z_{\text{lo}} > 0$. Every 1-, 2-, and 3-site RDM is extracted using a meet-in-the-middle contraction (never transferring more than $4$ channels through traced sites) and normalized via the exact lemma
   $$\left\|\frac{\hat{\tilde{\rho}}}{\hat{z}} - \frac{\tilde{\rho}}{Z}\right\|_F \le \frac{\|\hat{\tilde{\rho}} - \tilde{\rho}\|_F + |Z - \hat{z}|}{\hat{z}} + \text{div\_err},$$
   using $\|\rho_{\text{exact}}\|_F \le \operatorname{Tr}(\rho_{\text{exact}}) = 1$.

4. **Certified interior-column difference bound:**
   For the $32$ boundary columns ($c \in [0, 15] \cup [1384, 1399]$), all 1-, 2-, and 3-site RDMs are extracted directly. For every interior column $c \in [16, 1383]$, all bonds lie in the 5-column window $[c-2, c+3)$. Using the exact scaling identity $L_{\text{true}}(c-2) \otimes R_{\text{true}}(c+3) = 2^{P_{\text{ref}}}(\alpha_c^{-1} L^{\text{sc}}_{c-2}) \otimes (\beta_c R^{\text{sc}}_{c+3})$ for any positive scalar $\alpha_c$, `run.py` rigorously bounds $\|\alpha_c^{-1} L^{\text{sc}}_{c-2} - L^{\text{sc}}_{c_{\text{ref}}-2}\|_2$ and $\|\beta_c R^{\text{sc}}_{c+3} - R^{\text{sc}}_{c_{\text{ref}}+3}\|_1$, propagating through $\mu_{\text{col}}^5 / z_{\text{lo}}$ to obtain an exact per-column entrywise deviation bound ($\le 1.24 \times 10^{-5}$ across all $1368$ interior columns) added onto the certified RDMs of the reference column $c_{\text{ref}} = 700$.

5. **Dressed operators and final sum:**
   Each unique dressed operator $O_b = U_b^T \tilde{h}_b U_b$ (size $\le 64 \times 64$) is evaluated from the exact rational matrices $u_1, u_2$ and certified $\sqrt{3}/2$ enclosure with rigorous Frobenius error $\delta_{O, b}$ (using exact $\|U_b\|_2 = 1$, $\|H_\pm\|_2 = 3/4$, $\|O_b\|_F = \sqrt{3 \cdot 2^{n_q - 4}}$). Summing all $29{,}400$ upper bounds in `ROUND_CEILING` `Decimal` and dividing by $WL = 9800$ yields:
   - Point estimate: $e_{\text{fl}} = -0.540816454$
   - Total certified error margin: $\text{err}_{\text{ub}} = 1.219 \times 10^{-4}$
   - Certified upper bound: $e_{\text{UB}} = -0.540694588 \le -0.54069$.

---

## 5. Independent verification, parameters, and resource usage

- **Independent exact tests (run offline during development):**
  - Verified $U_{\text{twist}}^\dagger H_{\text{iso}} U_{\text{twist}} = \tilde{H}$ identically on the full $3 \times 3$ periodic torus (max matrix entry error $1.55 \times 10^{-15}$).
  - Verified the light-cone RDM evaluator and `run.py`'s meet-in-the-middle contraction against a full $24$-qubit exact state-vector simulation of two vertically tiled $3 \times 4$ strips (all $36$ bonds matched to $5.14 \times 10^{-16}$, certified upper bound strictly bracketing the exact value by $+2.51 \times 10^{-12}$), plus a $24$-qubit $2 \times 6$ single-seam test exercising $6$-qubit ($64 \times 64$) light cones (all $43$ bonds matched to $8.57 \times 10^{-16}$).
- **Parameters:** $W = 7$, $\chi = 128$, $q = 15$ (`int16` dyadic precision $2^{-15}$), $L = 1400$, $c_{\text{pad}} = 16$, $29{,}400$ certified bonds.
- **File size:** `run.py` is $489{,}835$ bytes (using Python 3.12 stdlib `lzma` + Base85 on byte-shuffled `int16` tensors; only stdlib + `numpy`).
- **Expected runtime & memory (1 CPU, `OPENBLAS_NUM_THREADS=1`):** ~48 seconds wall time (well under the 600 s sandbox limit) and ~786 MB peak working set (well under the 2 GB limit).

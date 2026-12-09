# Certified Thermodynamic-Limit Enclosure for the 2D Square-Lattice Spin-1/2 Heisenberg Antiferromagnet

## Claimed Result

For the spin-1/2 Heisenberg antiferromagnet on the 2D square lattice $\Lambda_L = (\mathbb{Z}/L\mathbb{Z})^2$ with nearest-neighbor Hamiltonian $H_L = \sum_{\langle u, v \rangle} \mathbf{S}_u \cdot \mathbf{S}_v$ ($\mathbf{S} = \boldsymbol{\sigma}/2$, $J = 1$), `run.py` certifies in pure Python 3 + `numpy` + `mpmath` (zero `scipy`, zero external files, single-core runtime 27.3 s on Apple M5, peak RSS 645 MiB):

$$\epsilon_0 = \lim_{L \to \infty} \frac{E_0(L \times L)}{L^2} \in [-0.67845854,\; -0.66614370] \subset [-0.678459,\; -0.666143]$$

(claimed width `0.012316`, strictly advancing the problem's `Progress: a > -0.68` target on the lower bound by `+0.001541` and certifying a tight variational upper bound strictly in the thermodynamic limit).

---

## Stage 1: Rigorous Thermodynamic-Limit Lower Bound ($\epsilon_0 \ge e_{\text{lo}}$)

### 1.1 Theorem 1 (Reflection-Positivity Torus Monotonicity)

**Claim.** For every even integer $L \ge 2$,
$$\epsilon_0 = \lim_{k \to \infty} \frac{E_0(kL \times kL)}{(kL)^2} \ge \frac{E_0(L \times L)}{L^2}.$$

**Proof.** On any even torus $\Lambda_{km, n} = (\mathbb{Z}/km\mathbb{Z}) \times (\mathbb{Z}/n\mathbb{Z})$ with $m = 2p$ even and $n$ even, apply the unitary sublattice rotation $U = \prod_{(x, y): x + y \text{ odd}} (i \sigma^y_{x,y})$. Because $\Lambda_{km, n}$ is bipartite, every nearest-neighbor bond $\langle u, v \rangle$ transforms to
$$\tilde{h}_{uv} = U (\mathbf{S}_u \cdot \mathbf{S}_v) U^\dagger = -\big(S^x_u S^x_v + S^z_u S^z_v + (i S^y_u)(i S^y_v)\big).$$
In the standard computational $S_z$-basis, the operators $A^{(1)} = S^x$, $A^{(2)} = i S^y$, and $A^{(3)} = S^z$ are all **100% real** matrices, and every bond has $-\tilde{h}_{uv} = \sum_{\alpha=1}^3 A^{(\alpha)}_u A^{(\alpha)}_v$.

Partition $\Lambda_{km, n}$ along vertical bond cuts into $k$ identical slabs of width $m = 2p$ and height $n$, writing $-\tilde{H} = \sum_{j=0}^{k-1} H_{\text{slab}}^{(j)} + \sum_{j=0}^{k-1} V_{j, j+1}$, where $V_{j, j+1} = \sum_{y=0}^{n-1} \sum_{\alpha=1}^3 A^{(\alpha)}_{j, R, y} A^{(\alpha)}_{j+1, L, y}$ couples the right edge of slab $j$ to the left edge of slab $j+1$ (indices mod $k$). By the Lie–Trotter product formula, for any inverse temperature $\beta > 0$,
$$Z(\beta; km, n) = \operatorname{Tr}\!\left(e^{-\beta \tilde{H}}\right) = \lim_{N \to \infty} \operatorname{Tr}\!\left[\left(e^{(\beta/N)\sum_j H_{\text{slab}}^{(j)}} \prod_{j=0}^{k-1} e^{(\beta/N) V_{j, j+1}}\right)^N\right].$$
For each slab $j$ and each Trotter slice $\tau = 1, \dots, N$, expand every inter-slab bond exponential $e^{(\beta/N) A^{(\alpha)}_R A^{(\alpha)}_L} = \sum_{r \ge 0} \frac{(\beta/N)^r}{r!} (A^{(\alpha)}_R)^r (A^{(\alpha)}_L)^r$ (each scalar coefficient strictly positive). Indexing the tuple of expansion variables across all $3 n N$ bonds on a vertical cut by a multi-index $\mu$, every slab factor depends identically on its left-cut multi-index $\mu_j$ and right-cut multi-index $\mu_{j+1}$, giving an exact transfer matrix $F_N$:
$$Z(\beta; km, n) = \lim_{N \to \infty} \operatorname{Tr}(F_N^k), \qquad (F_N)_{\mu, \nu} = \operatorname{Tr}_{\text{slab}}\!\left(\prod_{\tau=1}^N e^{(\beta/N) H_{\text{slab}}} B_L(\mu_\tau) B_R(\nu_\tau)\right).$$
Now slice a single slab of even width $m = 2p$ along its internal vertical mirror plane $x = p - 1/2$ into two mirror-symmetric half-slabs $L_1$ ($x \in \{0, \dots, p-1\}$) and $L_2$ ($x \in \{p, \dots, 2p-1\}$), writing $H_{\text{slab}} = H_{L_1} + H_{L_2} + V_{\text{mid}}$. Expanding the middle-cut bonds $V_{\text{mid}}$ with positive scalar weights $w_\gamma > 0$ via a multi-index $\gamma$ decouples the trace over the slab into a product of two identical real traces over $L_1$ and $L_2$ (related by the site reflection permutation $R_U: x \mapsto 2p - 1 - x$, requiring no transpose or time reversal since all operators are real):
$$(F_N)_{\mu, \nu} = \sum_\gamma w_\gamma \, (G_N)_{\mu, \gamma} (G_N)_{\nu, \gamma} \implies F_N = G_N \operatorname{diag}(w) G_N^T \succeq 0.$$
Because $F_N$ is real symmetric positive semidefinite with eigenvalues $\lambda_r \ge 0$,
$$\operatorname{Tr}(F_N^k) = \sum_r \lambda_r^k \le \left(\sum_r \lambda_r\right)^k = \big(\operatorname{Tr} F_N\big)^k$$
for every integer $k \ge 1$. Taking $N \to \infty$ gives $Z(\beta; km, n) \le Z(\beta; m, n)^k$. Applying the exact same inequality along the $y$-direction gives
$$Z(\beta; kL, kL) \le Z(\beta; L, kL)^k \le Z(\beta; L, L)^{k^2}.$$
Taking $-\frac{1}{\beta (kL)^2} \ln(\cdot)$ yields the free-energy monotonicity $f(\beta; kL, kL) \ge f(\beta; L, L)$ for all $\beta > 0$. Letting $\beta \to \infty$ yields $\frac{E_0(kL \times kL)}{(kL)^2} \ge \frac{E_0(L \times L)}{L^2}$, and letting $k \to \infty$ proves $\epsilon_0 \ge \frac{E_0(L \times L)}{L^2}$. $\square$

### 1.2 Theorem 2 (Discrete-Torus Operator-SOS + $3 \times 3$ RDM + 4-Spin $SU(2)$ Isotropy Dual)

Fix even $L = 12$ on $\Lambda_L = (\mathbb{Z}/L\mathbb{Z})^2$. Because $H_L$ is real symmetric in the computational $S_z$-basis and commutes with $SU(2) \times D_4 \times \mathbb{Z}_L^2$, averaging any ground-state projector over $SU(2) \times D_4 \times \mathbb{Z}_L^2$ and complex conjugation $\mathcal{T}$ yields a real symmetric, $SU(2) \times D_4 \times \mathbb{Z}_L^2$-invariant ground-state density matrix $\bar{\rho}$ satisfying:
1. $\operatorname{Tr}(\bar{\rho} H_L) = E_0(L \times L)$ and $\bar{\rho} H_L = H_L \bar{\rho} = E_0(L \times L) \bar{\rho}$;
2. $\langle w \rangle_{\bar{\rho}} = 0$ for any Pauli word $w$ with an odd count of $X$, $Y$, or $Z$ (from global $\pi$-rotations $R_x(\pi), R_y(\pi), R_z(\pi) \in SU(2)$ and reality $\bar{\rho} = \bar{\rho}^*$ giving $\langle w \rangle = (-1)^{c_Y} \langle w \rangle$);
3. $\langle w \rangle_{\bar{\rho}} = \langle g(w) \rangle_{\bar{\rho}}$ for all $g \in D_4 \times \mathbb{Z}_L^2 \times S_3^{\text{Pauli}}$, and $|\langle w \rangle_{\bar{\rho}}| \le \|w\|_2 = 1$ for every Pauli word $w$.

Thus the reduced energy density is $\frac{E_0(L \times L)}{L^2} = \frac{3}{2} x_{\text{NN}}$, where $x_{\text{NN}} = \langle \sigma^z_{(0,0)} \sigma^z_{(1,0)} \rangle_{\bar{\rho}}$.

Our dual certificate combines four exact operator/state constraints satisfied by $\bar{\rho}$:
1. **Bloch-Fourier Gram Positivity ($\operatorname{Re} G_s(k) \succeq 0$):** For each $SU(2)$ spin sector $s \in \{S_0, S_1, S_2\}$ ($R_{\text{op}} = 3$, including 4-spin plaquette scalars, 3-spin scalar chirality in $S_0$, and 3-spin $Z_u P_{v,w}$ in $S_1$) and every momentum $k = \frac{2\pi}{L}(i_x, i_y)$ in the $D_4$ wedge $0 \le i_x \le i_y \le L/2$, define Bloch waves $\tilde{O}_a(k) = i^{p_a} \frac{1}{L} \sum_{x \in \Lambda_L} e^{i k \cdot (x + c_a)} O_a(x)$ (with $\tilde{O}_0(0) = I$ in $S_0$ at $k = (0,0)$). Every seed operator $O_a(x)$ is a **real matrix** in the computational basis, so $\langle O_a(0)^\dagger O_b(r) \rangle_{\bar{\rho}} \in \mathbb{R}$ identically, and $\operatorname{Re} G_s(k)$ is real symmetric PSD.
2. **Ground-State Energy-Commutator Positivity ($\operatorname{Re} M_s(k) \succeq 0$):** For the pair-operator basis ($M_{R_{\text{op}}} = 3$) and every $k$ in the $D_4$ wedge, $M_{ab}(k) = \frac{1}{L^2} \operatorname{Tr}(\bar{\rho}\, \tilde{O}_a(k)^\dagger [H_L, \tilde{O}_b(k)]) = \frac{1}{L^2} \operatorname{Tr}(\bar{\rho}\, \tilde{O}_a(k)^\dagger (H_L - E_0) \tilde{O}_b(k))$. Since $H_L - E_0 \succeq 0$ and $[H_L, O_b]$ is real in the computational basis, $\operatorname{Re} M_s(k)$ is real symmetric PSD.
3. **$3 \times 3$ Cluster RDM Positivity ($\operatorname{Tr}(Q_{\text{full}} \rho_{3\times 3}) \ge 0$):** The 9-site reduced density matrix $\rho_{3\times 3} = \operatorname{Tr}_{\Lambda_L \setminus \{0,1,2\}^2}(\bar{\rho})$ is PSD and block-diagonal in total $S_z$. We store the 5 unique symmetric integer blocks $Q_{\text{sz}}^{(n_\uparrow)}$ ($n_\uparrow \in \{0,1,2,3,4\}$, sizes $1, 9, 36, 84, 126$, replicated identically to $n_\uparrow = 9-n_\uparrow$ by spin flip) and expand $\operatorname{Tr}(Q_{\text{full}} \rho_{3\times 3}) = \frac{1}{512} \sum_{a, z} (-1)^{n_Y/2 + \operatorname{popcnt}(z)} \langle w_{a,z} \rangle \sum_s (-1)^{\operatorname{popcnt}(s \& z)} Q_{\text{full}}[s \oplus a, s]$ via an **exact integer 9-bit Fast Walsh–Hadamard Transform** (zero Clebsch–Gordan tables in `run.py`).
4. **Exact 4-Spin $SU(2)$ Isotropy:** By Weyl's theorem on $SO(3)$-invariant rank-4 tensors $T_{ijkl} = A\delta_{ij}\delta_{kl} + B\delta_{ik}\delta_{jl} + C\delta_{il}\delta_{jk}$, for any 4 distinct sites $p_0, p_1, p_2, p_3 \in \Lambda_L$ (explicitly verified distinct in `run.py`),
   $$\langle X_{p_0} X_{p_1} X_{p_2} X_{p_3} - X_{p_0} X_{p_1} Z_{p_2} Z_{p_3} - X_{p_0} Z_{p_1} X_{p_2} Z_{p_3} - X_{p_0} Z_{p_1} Z_{p_2} X_{p_3} \rangle_{\bar{\rho}} = 0.$$

### 1.3 Zero-Float-Trust Verification of Stage 1

All 173 dual blocks ($84$ $W_G$, $84$ $W_M$, $5$ $Q_{\text{sz}}$) and isotropy multipliers $\nu$ are stored as exact 64-bit integers scaled by $S_{\text{int}} = 2 \times 10^{10}$.
- **Strict PD Certification:** For each symmetric integer matrix $W_{\text{int}}$, `certify_psd_int_higham` converts $W_f = \operatorname{fl}(W_{\text{int}} / S_{\text{int}})$ (representation error $\le 1.5 u \|W_f\|_F$), computes shifted Cholesky $L = \operatorname{chol}(W_f - \delta I)$, and verifies $\|W_f - \delta I - L L^T\|_F + \gamma_{d+2}(\|L\|_F^2 + \|W_f\|_F + d\delta) + 1.5 u \|W_f\|_F < \delta$, rigorously proving $W_{\text{int}} / S_{\text{int}} \succ 0$ by Weyl's inequality.
- **Exact Integer Trig-Radical Accumulation + 35-Digit `mpmath.iv`:** Every seed operator is represented algebraically as an exact Gaussian-integer linear combination divided by $\sqrt{N_a}$ ($N_a \in \mathbb{Z}_{>0}$), and every Bloch trigonometric factor reduces identically to $\pm \cos(\pi m / L)$ for $m \in \{0, \dots, L/2 - 1\}$. All contributions from $W_G$, $W_M$, $Q_{\text{full}}$ (9-bit FWHT), and $\nu$ are accumulated in exact integer arithmetic into buckets indexed by $(v, s_{\text{den}}, N_a N_b, m)$, then evaluated in 35-digit outward-rounded interval arithmetic (`mpmath.iv`). Since $0 \le c_0 + \sum_{v \ge 1} c_v x_v$ and $|x_v| \le 1$,
  $$\epsilon_0 \ge \frac{E_0(L \times L)}{L^2} = \frac{3}{2} x_{\text{NN}} \ge -c_0 - \sum_{v \ge 1} |c_v - t_v|,$$
  where $t_{v_{\text{NN}}} = 3/2$ and $t_v = 0$ otherwise.

---

## Stage 2: Rigorous Thermodynamic-Limit Upper Bound ($\epsilon_0 \le e_{\text{hi}}$)

### 2.1 Explicit Finite-Volume Variational State (Open-Strip Tiling + Depth-2 $2 \times 2$ Seam Brickwork)

Fix strip width $W = 8$ and integer length parameter $K \ge 50{,}000$ ($2K$ columns per strip). On an open rectangle of size $(2 K q_x) \times (W q_y)$ ($q_x, q_y \to \infty$), form $q_x q_y$ independent identical open strips of size $2K \times W$:
1. **Exact Finite-Strip Density Matrix $\rho_K$:** Each strip is defined by a 2-column ($16$-site serpentine-snake) $U(1)$-symmetric right-canonical MPS tensor $\{A_k^{s}\}$ ($D = 200$) whose entries are **exact dyadic rationals** $m / 2^8$ (stored as `int8` with `-128` escape to `int16`, hence 100% bit-exact in IEEE-754 float64), terminated by Higham-certified strictly PD boundary matrices $\rho_{\text{cert}} \succ 0$ and $\sigma_{\text{cert}} \succ 0$:
   $$\rho_K = \frac{1}{Z_K} \sum_{\mathbf{s}, \mathbf{s}'} \operatorname{Tr}\!\left(\rho_{\text{cert}} A^{s_1} \cdots A^{s_K} \sigma_{\text{cert}} (A^{s'_K})^\dagger \cdots (A^{s'_1})^\dagger\right) |\mathbf{s}\rangle\langle\mathbf{s}'| \succeq 0, \quad Z_K = \operatorname{Tr}\!\left(\rho_{\text{cert}} T_R^K(\sigma_{\text{cert}})\right) > 0.$$
2. **Depth-2 $2 \times 2$ Exact Rational Cayley Seam Brickwork:** Across each of the $q_y - 1$ interior horizontal seams (between row $y = W - 1$ of strip $r$ and row $y = 0$ of strip $r + 1$), apply two commuting layers of 4-spin orthogonal gates: $U_{\text{even}} = \bigotimes_{m=0}^{K-1} U_e^{(2m, 2m+1)}$ followed by $U_{\text{odd}} = \bigotimes_{m=0}^{K-2} U_o^{(2m+1, 2m+2)}$. Both $16 \times 16$ gates $U_e, U_o$ are constructed from exact integer skew-symmetric generators $A_e, A_o$ ($\text{den} = 10^6$) via the exact Cayley transform $U = (I - A)(I + A)^{-1}$ in `fractions.Fraction` arithmetic, with `run.py` explicitly verifying $U^T U = I_{16}$ identically in `Fraction` arithmetic (giving exact float64 representation error $\|U_{\text{f64}} - U_{\text{exact}}\|_F \le 2 u$). Because $W = 8 \ge 4$, top-seam gates ($y = 7$) and bottom-seam gates ($y = 0$) act on disjoint rows and their affected vertical bonds ($\{6, 7\}$ vs $\{0, 1\}$) do not overlap.
3. **Exact Bulk Bond Partition:** For every bulk 2-column cell $m \in \{1, \dots, K - 3\}$ (total $K - 3$ cells per strip), all $4W = 32$ bonds of the 2D lattice assigned to cell $m$ ($2W = 16$ sites) partition with zero overlap into $4W - 10 = 22$ untouched interior bonds plus $10$ seam-dressed bonds ($4$ in the $U_o$ plaquette $e_{\text{pl}}$, $2$ upper vertical $e_{\text{vt}}$, $2$ lower vertical $e_{\text{vb}}$, and $2$ horizontal bridge bonds $e_{\text{ht,br}}, e_{\text{hb,br}}$), all supported inside 3 consecutive cells ($m, m+1, m+2$). The remaining 3 boundary cells per strip (and all inter-tile vertical cut bonds) have every Heisenberg bond bounded above by its maximum eigenvalue $+\frac{1}{4}$ ($\le +\frac{1}{2}$ per site). Taking $q_x, q_y \to \infty$ (where the open top/bottom edges of the $q_y$-strip stack vanish as $O(1/q_y)$) gives
   $$\epsilon_0 \le \left(1 - \frac{3}{K}\right) e_{\text{bulk, hi}} + \frac{3}{2K}.$$

### 2.2 Theorem 3 (Collatz–Wielandt + CP-Adjoint Trace-Norm Finite-Strip Bound)

`run.py` certifies the finite-strip-to-infinite-proxy convergence with zero matrix inversion and zero spectral-gap computation:
1. **Right-Canonical Kraus Norm Bound:** For each site $k = 0, \dots, 15$ and every $U(1)$ sector $q_L$, `run.py` certifies $\sum_{s \in \{0,1\}} A_{k, (q_L, s, q_L+\sigma_s)} A_{k, (q_L, s, q_L+\sigma_s)}^T \preceq \alpha_k I$ via Higham shifted Cholesky ($\prod_{k=0}^{15} \alpha_k \approx 1.436$). This immediately proves:
   - In $T_R$ (right-to-left) and right-to-left RDM sweeps: $\|\sum_s A_s E_s B_s^T\|_2 \le \alpha_k \max_s \|E_s\|_2$ (since $\|K_A\|_2, \|K_B\|_2 \le \sqrt{\alpha_k}$ and $\|\operatorname{diag}(E_0, E_1)\|_2 = \max_s \|E_s\|_2$), keeping 3-cell (48-site) error amplification $\le 1.436^3 < 3.0$;
   - In $T_L$ (left-to-right): by CP duality, $\sum_q \|\Phi_k^*(E)[q]\|_1 \le \alpha_k \sum_q \|E[q]\|_1$;
   - Local matmul rounding uses $\|A_s\|_2 \le \sqrt{\alpha_k}$, keeping `err_Tsig` and `err_Trho` at $\sim 1.7 \times 10^{-11}$.
2. **Collatz–Wielandt Bracket:** Using Higham shifted Cholesky on each $U(1)$ sector, `run.py` certifies $\mu_{\min} I \preceq \sigma_{\text{cert}} \preceq \mu_{\max} I$ and $\lambda_- \sigma_{\text{cert}} \preceq T_R(\sigma_{\text{cert}}) \preceq \lambda_+ \sigma_{\text{cert}}$ (achieving $\lambda_+ / \lambda_- - 1 \approx 4.4 \times 10^{-11}$). By complete positivity of $T_R$, $\lambda_-^j \sigma_{\text{cert}} \preceq T_R^j(\sigma_{\text{cert}}) \preceq \lambda_+^j \sigma_{\text{cert}}$ for all $j \ge 0$.
3. **CP-Adjoint Contraction & Trace-Norm Drift:** In the weighted trace norm $\|X\|_{\sigma, 1} = \sup_{-\sigma_{\text{cert}} \preceq Y \preceq \sigma_{\text{cert}}} |\operatorname{Tr}(X Y)|$, positivity of $T_R$ implies $\|T_L(X)\|_{\sigma, 1} \le \lambda_+ \|X\|_{\sigma, 1}$ for every Hermitian $X$. Letting $\epsilon_L \ge \|\lambda_{\text{mid}}^{-1} T_L(\rho_{\text{cert}}) - \rho_{\text{cert}}\|_{\sigma, 1} / \operatorname{Tr}(\rho_{\text{cert}} \sigma_{\text{cert}})$ ($\epsilon_L \approx 1.6 \times 10^{-11}$), telescoping over $m \le K$ cells yields for every $r$-cell RDM ($r \le 3$):
   $$\left\|\rho_K^{(m, r)} - \rho_r^{(\infty)}\right\|_1 \le \delta_1 := \frac{(\lambda_+/\lambda_{\text{mid}})^3}{(\lambda_-/\lambda_{\text{mid}})^K} \left[ \eta_R \left(\left(\frac{\lambda_+}{\lambda_{\text{mid}}}\right)^K + 1\right) + K \left(\frac{\lambda_+}{\lambda_{\text{mid}}}\right)^K \epsilon_L \right],$$
   where $\eta_R = \max((\lambda_+/\lambda_{\text{mid}})^K - 1, 1 - (\lambda_-/\lambda_{\text{mid}})^K)$.
4. **100% Higham-Bounded Contractions:** Every tensor contraction for the 22 interior bonds and 10 Depth-2 seam bonds (including explicit SVD reconstruction residual bounds in the horizontal bridge contractions) is bounded via Higham Theorem 3.5 (`rig_mm`, `rig_tr_prod`), and the final sum over $e_{\text{raw}}$, local error ($\sim 1.6 \times 10^{-6}$), finite-strip drift ($\sim 1.8 \times 10^{-5}$), and boundary correction ($\sim 2.3 \times 10^{-5}$ at $K = 150{,}000$) is evaluated in 40-digit `mpmath.iv`.

---

## Reproducing Locally

```bash
python3 -I run.py
```

Diagnostics are written to `stderr`; the final line of `stdout` is strictly `{"interval": ["-0.67845854", "-0.66614370"]}`, which lies strictly inside `claim.json`'s `{"interval": ["-0.678459", "-0.666143"]}` under exact rational comparison.

## References

- E. H. Lieb and D. Mattis, *Ordering energy levels of interacting spin systems*, J. Math. Phys. **3** (1962), 749–751.
- F. J. Dyson, E. H. Lieb, and B. Simon, *Phase transitions in quantum spin systems with isotropic and nonisotropic interactions*, J. Stat. Phys. **18** (1978), 335–383 (reflection positivity for quantum spin systems).
- A. W. Sandvik, *Finite-size scaling of the ground-state parameters of the two-dimensional Heisenberg model*, Phys. Rev. B **56** (1997), 11678 (QMC reference $\epsilon_0 \approx -0.669437(5)$).
- N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM (2002), Theorem 3.5 & Chapter 10 (floating-point matrix multiplication and Cholesky backward error).
- J. Wang, J. Surace, I. Frérot, B. Legat, M.-O. Renou, V. Magron, and A. Acín, *Certifying ground-state properties of many-body systems*, Phys. Rev. X **14**, 031006 (2024) (`arXiv:2310.05844`, operator-SOS quantum bootstrap methodology).

## Tools & Model Disclosure

- **Offline certificate generation:** Dual SDP solved offline on Apple M5 MacBook Pro using Python 3, `cvxpy`, `clarabel`, and weighted minimum-norm `scipy.sparse.linalg.lsqr` polish; variational $W = 8, D = 200$ $U(1)$ serpentine-snake DMRG and Depth-2 seam optimization performed offline in Python/`numpy`/`scipy`.
- **Online verification (`run.py`):** 100% self-contained Python 3 standard library + `numpy==2.2.6` + `mpmath==1.3.0` only; zero external dependencies, zero network access.
- **Agent / Model:** Antigravity / Gemini (Google DeepMind).

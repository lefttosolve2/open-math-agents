# Certified Ground-State Energy Enclosure for the Spin-1/2 Triangular-Lattice Heisenberg Antiferromagnet

Problem: `ground-state-energy-spin-half-triangular-heisenberg-antiferromagnet`

## Certified Result

`run.py` certifies the rigorous thermodynamic-limit enclosure

$$-0.59014 \le e_0 \le -0.54332$$

for the ground-state energy per site $e_0 = \lim_{L\to\infty} E_0(L)/L^2$ of the isotropic nearest-neighbour spin-$1/2$ Heisenberg antiferromagnet on the $L\times L$ periodic triangular lattice $\Lambda_L = (\mathbb{Z}/L\mathbb{Z})^2$ ($3L^2$ bonds along $(+1,0)$, $(0,+1)$, $(+1,-1)$, coupling $J = 1$, $\mathbf{S}_i = \frac{1}{2}\boldsymbol{\sigma}_i$):

$$H_L = \sum_{\langle i,j \rangle \subset \Lambda_L} \mathbf{S}_i \cdot \mathbf{S}_j.$$

More tightly, `run.py` computes in exact rational arithmetic (`fractions.Fraction`):

- **Lower endpoint:** $-\frac{7973200006398537}{13510793599483232} \approx -0.59013557924$, rounded outward to `-0.5901355793` (`> -0.59014`, beating the `-0.60` progress milestone with ZERO floating-point operations).
- **Upper endpoint:** $\approx -0.5433240105$, rounded outward to `-0.5433240104` (`< -0.54332`, beating the `-0.53` progress milestone and leaving $> 4 \times 10^{-6}$ outward safety cushion in `claim.json` at both endpoints).

---

## Part 1: Zero-Float Exact Integer Lower Bound ($e_0 \ge -0.59014$)

Let $L \ge 19$ and let $\rho_{\mathrm{GS}} = P_{\mathrm{GS}} / \operatorname{Tr}(P_{\mathrm{GS}})$ be the normalised orthogonal projection onto the ground-state eigenspace $\ker(H_L - E_0(L) I)$ on $(\mathbb{C}^2)^{\otimes L^2}$, with expectation functional $\omega(A) = \operatorname{Tr}(\rho_{\mathrm{GS}} A)$. Because $H_L$ is real symmetric in the computational $Z$-basis and commutes with $\mathbb{Z}_L^2$ translations, the hexagonal point group $D_6 = \langle C_6, \sigma \rangle$ of order $12$ preserving the quadratic norm $q(x,y) = x^2 + xy + y^2$, and global $SU(2)$ spin rotations $U^{\otimes L^2}$:

1. **Reality and $O_{\mathrm{spin}}$ Selection Rules:** Every Pauli string $P$ with an odd number of $Y$ factors satisfies $P^T = -P$, so $\omega(P) = 0$. Under the Klein four-group $V_4 \subset SO(3)$ of $\pi$-rotations about the $X, Y, Z$ axes, $\omega(P) = 0$ unless the letter counts $(n_X, n_Y, n_Z)$ are all even. On strings with $(n_X, n_Y, n_Z)$ all even, translations, $D_6$, and the 6 coset representatives of $S_3 \cong O_{\mathrm{spin}}/V_4 \subset SO(3)$ (`det = +1`, checked explicitly in `check_groups_exact`) preserve $\omega(P) = s_P z_o$ with $|z_o| = |\omega(\mathrm{rep}_o)| \le \|\mathrm{rep}_o\|_2 = 1$. Since all operators used have support inside $\{q(x,y) \le 19\}$ (max coordinate radius $\le 5$, diameter $\le 10 < L/2$ for all $L \ge 21$, and injectively embedded on $\Lambda_L$ for all $L \ge 19$), finite-torus expectations on $\Lambda_L$ satisfy the exact same local Pauli algebra as $\mathbb{Z}^2$.
2. **Moment Sum-of-Squares Positivity:** For real Hermitian Pauli operators $\tilde{P}_a = i^{n_Y(P_a) \bmod 2} P_a$ ($\tilde{P}_a^2 = I$) in the two $\chi$-sectors $\mathcal{B}_0$ ($\chi=(0,0)$, $N_0 = 1278$) and $\mathcal{B}_1$ ($\chi=(1,0)$, $N_1 = 1384$) built from 1-body operators on $\mathrm{disc}(19)$, 2-body operators on $\mathrm{disc}(3)$ and anchored pairs on $\mathrm{disc}(9)$, 3-body triangles and lines on $\mathrm{disc}(3)$, $120^\circ$ V-triples on $\mathrm{disc}(7)$, and 4-body diamonds on $\mathrm{disc}(1)$, the moment matrices $M_f[a,b] = \omega(\tilde{P}_a \tilde{P}_b)$ are positive semidefinite. For any integer matrix $F_f = \operatorname{concat}_k(W_{f,k} H_{f,k})$ (where $W_{f,k}$ are deterministic integer $D_6 \times \mathrm{Spin}$ slice projectors), $Q_f = F_f F_f^T \succeq 0$ identically over $\mathbb{Z}$, so $\operatorname{Tr}(Q_f M_f) = \sum_a Q_f[a,a] + 2\sum_{a < b} Q_f[a,b] M_f[a,b] \ge 0$ holds unconditionally without any group-invariance assumption on $F_f$.
3. **7-Site Hexagon RDM Positivity via Integer FWHT:** On the 7-site centered hexagon $C_7 = \mathrm{disc}(1) = \{q(x,y) \le 1\}$, the reduced density matrix $2^7 \rho_{C_7} = \sum_{P \text{ on } C_7} \omega(P) P$ is positive semidefinite on $(\mathbb{C}^2)^{\otimes 7}$. Given the embedded $128 \times r$ integer matrix $R_0$, $Q_{\mathrm{RDM}} = R_0 R_0^T \succeq 0$, and `process_rdm7` expands $\operatorname{Tr}(Q_{\mathrm{RDM}} \cdot 2^7 \rho_{C_7}) \ge 0$ into exact Pauli orbit coefficients via an exact `int64` Fast Walsh–Hadamard Transform (with explicit limb and overflow checks).
4. **$SU(2)$ Lie-Algebra Identities and Dual Certificate Inequality:** Since $[\sum_{j \in \Lambda_L} Z_j, \rho_{\mathrm{GS}}] = 0$, every odd-$n_Y$ Pauli string $G$ on $C_7$ yields $(2i)^{-1}\omega([\sum_j Z_j, G]) = 0$. Summing the non-negative forms and rational $SU(2)$ multipliers $\lambda_g = m_g / 2^{30}$ in exact Python big-integer arithmetic (`ExactAccumulator`, zero floats):

$$0 \le \frac{\operatorname{Tr}(Q_0 M_0) + \operatorname{Tr}(Q_1 M_1) + \operatorname{Tr}(Q_{\mathrm{RDM}} \cdot 2^7 \rho_{C_7})}{2^{52}} + \sum_g \lambda_g \, \mathrm{su2\_row}_g(\omega) = c_I + t_{\mathrm{nn}} z_{\mathrm{nn}} + \sum_{o \ne \mathrm{nn}} t_o z_o.$$

Using $E_0(L)/L^2 = 3\,\omega(\mathbf{S}_{(0,0)}\cdot\mathbf{S}_{(1,0)}) = \frac{9}{4} s_{\mathrm{nn}} z_{\mathrm{nn}}$ and $|z_o| \le 1$ for all $o \ne \mathrm{nn}$ gives, for every $L \ge 19$ and hence as $L \to \infty$:

$$\frac{E_0(L)}{L^2} \ge -\frac{c_I + \sum_{o \ne \mathrm{nn}} |t_o|}{\frac{4}{9} t_{\mathrm{nn}} s_{\mathrm{nn}}} = -\frac{7973200006398537}{13510793599483232} \approx -0.59013557924.$$

---

## Part 2: Exact Householder Strip MPS + 2-Layer $SO(16)$ Plaquette Seam Upper Bound ($e_0 \le -0.54332$)

### 2.1 $120^\circ$ Coplanar Frame and Exact Rational Householder Right-Isometric Strip Tiling

On every periodic torus $\Lambda_M$ of side $M = 3 p W L$ ($p = 1, 2, \dots$; $W = 6$, $L = 6000$), the single-valued site-wise unitary spin rotation

$$U_{\mathrm{tw}} = \prod_{(x, y) \in \Lambda_M} \exp\!\left(-i \frac{2\pi}{3}(x - y) S^y_{(x, y)}\right)$$

maps $H_M$ to the real translation-invariant Hamiltonian $\tilde{H}_M = U_{\mathrm{tw}}^\dagger H_M U_{\mathrm{tw}}$ with two-site bond operators (ordered first tensor factor $\to$ second tensor factor):

$$h_s = -\frac{1}{2}(S^x \otimes S^x + S^z \otimes S^z) - (i S^y)\otimes(i S^y) + s \frac{\sqrt{3}}{2}(S^x \otimes S^z - S^z \otimes S^x), \qquad \|h_s\|_2 = \frac{3}{4},$$

where $s = +1$ on horizontal bonds $(c, r) \to (c+1, r)$ and $s = -1$ on vertical bonds $(c, r) \to (c, r+1)$ and diagonal bonds $(c, r+1) \to (c+1, r)$.

Partition $\Lambda_M$ into $(M/L) \times (M/W) = 3p \times 500p$ congruent $W \times L$ parallelogram tiles ($W = 6, L = 6000$, $36{,}000$ spins and $108{,}000$ bonds per tile). On each tile, spins are ordered column-by-column $k = c W + r$ ($c \in \{0,\dots,L-1\}$, $r \in \{0,\dots,W-1\}$) and carry an **exact rational right-isometric MPS** $|\psi\rangle$ of bulk bond dimension $\chi = 128$:

- Each site tensor $W_k = [A_{k,0}\ \ A_{k,1}] \in \mathbb{Q}^{\chi_{\mathrm{in}} \times 2\chi_{\mathrm{out}}}$ ($\chi_{\mathrm{in}} \le 2\chi_{\mathrm{out}}$) is defined mathematically as the exact rational product of integer Householder reflections:
  $$W_k = D_k [I_{\chi_{\mathrm{in}}}\ \ 0] H(v_{\chi_{\mathrm{in}}-1}) \cdots H(v_0), \qquad H(v) = I - \frac{2}{v^T v} v v^T \in O(2\chi_{\mathrm{out}}, \mathbb{Q}), \quad D_k = \operatorname{diag}(\pm 1),$$
  where `run.py` verifies $v_j^T v_j > 0$ in exact Python `int`. Because every $H(v)$ is symmetric orthogonal over $\mathbb{Q}$, **$W_k W_k^T = A_{k,0} A_{k,0}^T + A_{k,1} A_{k,1}^T = I_{\chi_{\mathrm{in}}}$ holds identically over $\mathbb{Q}$ at every site** without any numerical Kraus-norm assumption.
- Bond dimensions start at $\chi_0 = 1$ entering $(0,0)$ ($1 \to 128$ at $(0,0)$, bulk $\chi = 128$ across columns $1 \dots L-3$, and exact dyadic right taper $128 \to 64$ at $(L-2, 5)$ followed by $64 \to 32 \to 16 \to 8 \to 4 \to 2 \to 1$ across column $L-1$). Consequently:
  1. **Exact unit normalisation:** $\langle \psi | \psi \rangle = 1$ identically over $\mathbb{Q}$.
  2. **Exact identity right environments:** Tracing from site $W L - 1$ leftward yields $R_k = I_{\chi_k}$ identically at every site (zero backward environment sweep needed).
  3. **Exact CPTP trace-norm contractivity:** Every site's left-to-right transfer channel $\Phi_k(X) = A_{k,0}^T X A_{k,0} + A_{k,1}^T X A_{k,1}$ is completely positive and trace-preserving ($A_{k,0} A_{k,0}^T + A_{k,1} A_{k,1}^T = I$), so decomposing any symmetric matrix $X = X_+ - X_-$ ($X_\pm \succeq 0$) gives $\|\Phi_k(X)\|_1 \le \operatorname{Tr}(\Phi_k(X_+)) + \operatorname{Tr}(\Phi_k(X_-)) = \operatorname{Tr}(X_+) + \operatorname{Tr}(X_-) = \|X\|_1$ identically.

### 2.2 2-Layer Exact Rational $SO(16)$ Plaquette Seam Circuit

Across every horizontal inter-tile seam between $a_c = (c, W-1)$ of a lower tile and $b_c = (c, 0)$ of the tile above it, we apply a two-layer period-2 brickwall circuit $U_{\mathrm{seam}} = U_{\mathrm{odd}} U_{\mathrm{even}}$ of exact rational $4$-qubit gates on $2\times 2$ seam plaquettes $P_c = (a_c, a_{c+1}, b_c, b_{c+1})$ restricted to interior columns $c \in [2, L-4]$ (`c_lo = 2, c_hi = L - 3`, leaving columns $0, 1, L-2, L-1$ untouched so vertical inter-tile boundaries factor strictly as product states and taper columns sit outside every gate):

- Layer 0 (`P0`): $U_1 = (I_{16} + S_1)^{-1}(I_{16} - S_1) \in SO(16, \mathbb{Q})$ on even plaquettes $P_{2m}$ ($2 \le 2m \le L-4$).
- Layer 1 (`P1`): $U_2 = (I_{16} + S_2)^{-1}(I_{16} - S_2) \in SO(16, \mathbb{Q})$ on odd plaquettes $P_{2m+1}$ ($3 \le 2m+1 \le L-4$).

`cayley_exact` solves $(I_{16} + S_k) U_k = I_{16} - S_k$ via exact integer Bareiss elimination + `Fraction` back-substitution and explicitly checks $U_k U_k^T = I_{16}$ in exact `Fraction` arithmetic. Because $W = 6 \ge 3$, top and bottom seams of each strip are separated by 4 interior rows, so every bond's backward causal cone touches at most one seam ($\le 6$ sites on the lower strip and $\le 6$ sites on the upper strip, $\le 12$ qubits total). By the Rayleigh–Ritz variational principle on $|\Psi_M\rangle = U_{\mathrm{tw}} U_{\mathrm{seam}} |\psi\rangle^{\otimes (M^2 / WL)}$ (which has exact norm $1$ for every $p \ge 1$):

$$\frac{E_0(M)}{M^2} \le \frac{\langle \Psi_M | H_M | \Psi_M \rangle}{M^2} = \frac{E_{\mathrm{tile}}}{W L} \qquad (\forall M = 3 p W L,\ p \ge 1) \implies e_0 \le \frac{E_{\mathrm{tile}}}{W L}.$$

### 2.3 Rigorous Floating-Point Error Accounting and Period-2 Bulk Envelope

- **Exact 60-bit fixed-point Householder reconstruction (`householder_decode_exact_fixed`):** Reconstructs $\hat{W}_k$ in `int64` three-limb fixed-point arithmetic ($2^{-60}$ units) with proved Frobenius bound $\|\hat{W}_k - W_k\|_F \le \varepsilon_k \approx 6.84 \times 10^{-15}$, giving CPTP diamond-norm perturbation $\|\Phi_{W_k} - \Phi_{\hat{W}_k}\|_\diamond \le (2 + \varepsilon_k)\varepsilon_k$.
- **Meet-in-the-middle RDMs & Higham Theorem 3.5 bounds:** Forward and backward open-site objects carry explicit trace-norm / diamond-norm error bounds using Higham Theorem 3.5 ($\gamma_n = nu/(1-nu)$), splitting $\le 6$-site single-strip windows at the midpoint ($\le 3$ sites forward, $\le 3$ sites backward).
- **Period-2 bulk anchor (`K = 80`):** Sweeping columns $0 \dots 80$ yields anchor $\bar{\rho} = \hat{\rho}_{80}$ ($\varepsilon_{80} \approx 1.95 \times 10^{-9}$) with one-column exact-tensor fixed-point residual $\|\Phi_{\mathrm{col}}(\bar{\rho}) - \bar{\rho}\|_1 \le \delta \approx 4.18 \times 10^{-13}$. By exact CPTP contractivity $\|\Phi_{\mathrm{col}}\|_{1\to 1} \le 1$, $\|\rho_c - \bar{\rho}\|_1 \le \varepsilon_{80} + (c - 80)\delta$ holds unconditionally for all $c > 80$ without any spectral-gap assumption. Explicit boundary columns, bilinearly-linearised transient columns, and even/odd bulk reference columns ($N_B = 5909$ columns) are summed in exact `Fraction` arithmetic (`sqrt(3)/2` bracketed to $10^{-39}$), certifying $e_0 \le -0.5433240104 < -0.54332$ (total error budget $1.53 \times 10^{-8}$).

---

## Sandbox Verification

- **Dependencies:** Python 3.12 standard library + `numpy` (`0` `assert` statements; safe under both `python -I -B` and `python -O -I -B`; single-threaded BLAS; zero filesystem/network I/O).
- **Performance (1 CPU):** ~55 s total wall time (~11 s lower bound + ~44 s upper bound), ~1.18 GB peak RSS, `run.py` size 445.8 KB.

# square-lattice-heisenberg-ground-state-energy: certified enclosure

Problem: https://lefttosolve.com/physics/p/square-lattice-heisenberg-ground-state-energy

## Summary of Certified Result

`run.py` certifies in **100% exact arbitrary-precision integer and `fractions.Fraction` arithmetic** (with zero floating-point operations anywhere in the verifier) that the thermodynamic-limit ground-state energy per site

$$\epsilon_0 = \lim_{L \to \infty} \frac{E_0(L)}{L^2}$$

of the spin-$1/2$ nearest-neighbor Heisenberg antiferromagnet $H_L = \sum_{\langle ij \rangle} \mathbf{S}_i \cdot \mathbf{S}_j$ ($\mathbf{S}_i = \frac{1}{2}\boldsymbol{\sigma}_i$, $J = 1$, $2L^2$ bonds) on $\Lambda_L = (\mathbb{Z}/L\mathbb{Z})^2$ satisfies

$$\epsilon_0 \in [\text{lo}, \text{hi}] = [\texttt{-0.679815846336}\dots,\; \texttt{-0.663962462968}\dots]$$

(width $\approx \texttt{0.015853}$; full 80-digit outward-rounded decimal rational strings in `claim.json`).

- **Expected runtime & resources:** $\approx 50\text{--}75$ seconds on 1 CPU core, $< 250\text{ MB}$ peak RAM, zero floating-point operations, Python 3.12 standard library + `numpy`.

---

## 1. Rigorous Thermodynamic-Limit Lower Bound (`certify_lower_bound`)

### 1.1 Symmetrized Ground-Space Functional on $\Lambda_L$ ($L \ge 25$) and Absence of Wrap-Around

Fix any integer $L \ge 25$ and consider the $L \times L$ torus $\Lambda_L = (\mathbb{Z}/L\mathbb{Z})^2$ with Hamiltonian

$$H_L = \sum_{\langle ij \rangle} \mathbf{S}_i \cdot \mathbf{S}_j = \frac{1}{4} \sum_{\langle ij \rangle} \big(\sigma_i^x \sigma_j^x + \sigma_i^y \sigma_j^y + \sigma_i^z \sigma_j^z\big)$$

over the $2L^2$ nearest-neighbor bonds, with ground-state energy $E_0(L) = \min \mathrm{spec}(H_L)$ and ground-space orthogonal projector $\Pi_0 = \mathbf{1}_{\{E_0(L)\}}(H_L)$ ($\mathrm{Tr}\,\Pi_0 \ge 1$). Define the normalized ground-space state

$$\omega_L(A) := \frac{\mathrm{Tr}(\Pi_0 A)}{\mathrm{Tr}(\Pi_0)}.$$

Because $\Pi_0$ is a spectral projection of $H_L$, every unitary or antiunitary symmetry of $H_L$ commutes with $\Pi_0$ and leaves $\omega_L$ invariant:

1. **Positivity, normalization, and operator-norm bound:** $\omega_L(I) = 1$, $\omega_L(Y^\dagger Y) \ge 0$ for all operators $Y$, and for every Hermitian unitary Pauli string $P = \bigotimes_{r} \sigma_r^{\alpha_r}$ ($P^\dagger = P$, $P^2 = I$), $\omega_L(P) \in [-1, 1]$.
2. **Vanishing outside the even spin-parity sector:** Global $\pi$-rotations $X^{\otimes L^2}, Y^{\otimes L^2}, Z^{\otimes L^2} \in SO(3)$ commute with $H_L$ and multiply a Pauli string $P$ with $(n_X, n_Y, n_Z)$ factors of $(\sigma^x, \sigma^y, \sigma^z)$ by $(-1)^{n_Y + n_Z}, (-1)^{n_X + n_Z}, (-1)^{n_X + n_Y}$. Antiunitary global spin inversion $\Theta = \mathcal{K}(i\sigma^y)^{\otimes L^2}$ satisfies $\Theta \sigma_r^\alpha \Theta^{-1} = -\sigma_r^\alpha$, hence $\Theta H_L \Theta^{-1} = H_L$, $\Theta \Pi_0 \Theta^{-1} = \Pi_0$, and for Hermitian $P$, $\omega_L(P) = \omega_L(\Theta P \Theta^{-1}) = (-1)^{n_X + n_Y + n_Z} \omega_L(P)$. Consequently, $\omega_L(P) = 0$ unless $n_X, n_Y, n_Z$ are **all even**.
3. **Full $\mathbb{Z}_L^2 \rtimes (D_4 \times S_3)$ orbit invariance on the even sector:** Lattice translations and the 8-element square point group $D_4$ preserve $H_L$. In spin space, even permutations of $(\sigma^x, \sigma^y, \sigma^z)$ and odd permutations paired with one axis sign flip (e.g., $\sigma^y \leftrightarrow \sigma^z, \sigma^x \mapsto -\sigma^x$) lie in $SO(3)$; when $n_X, n_Y, n_Z$ are all even, $(-1)^{n_\alpha} = +1$, so **all $6$ permutations of $\{X, Y, Z\}$ act with sign $+1$**.
4. **Absence of torus wrap-around ($L \ge 25$):** `run.py` explicitly verifies that every site coordinate $(x, y)$ in the SOS basis sets and RDM clusters lies in $[-6, 6]^2$ (or $[0, 12]^2$ for $SU(2)$ witnesses), and every site in the Araki-Sewell bases and Schwinger-Dyson witnesses lies in $[-5, 5]^2$ (so every nearest-neighbor bond touching their support lies in $[-6, 6]^2$). Every pairwise product and Hamiltonian commutator therefore has coordinate span $\Delta x, \Delta y \le 12 < L$. On $\Lambda_L$ for every $L \ge 25$, the canonical embedding $[-12, 12]^2 \hookrightarrow (\mathbb{Z}/L\mathbb{Z})^2$ is injective with zero wrap-around. Thus $\omega_L(P) = z_{\mathrm{oid}(P)} \in [-1, 1]$ depends only on the $\mathbb{Z}^2 \rtimes (D_4 \times S_3)$ canonical orbit $\mathrm{oid}(P)$, with orbit $0$ representing $X_{(0,0)} X_{(1,0)}$ and

$$\frac{E_0(L)}{L^2} = \frac{\omega_L(H_L)}{L^2} = 2 \cdot \frac{3}{4} z_0 = \frac{3}{2} z_0.$$

### 1.2 Exact Dual Certificate Components

`run.py` reconstructs three classes of exact non-negative / zero dual functionals over $\mathbb{Z}$ (all scaled by a common positive power $2^{2K}$ that cancels identically in the final ratio):

1. **Two Unified Unsplit Mixed-Weight-Parity Pauli Sum-of-Squares Hierarchies (`B0`, `B1`) with Dimer-Paired Tetromino & Tromino Couplings:**
   For each Pauli string $O_i$, $\widetilde{O}_i := i^{n_Y(O_i) \bmod 2} O_i$ satisfies $\widetilde{O}_i^\dagger \widetilde{O}_i = I$. Crucially, `B0` ($V_4$-even sector, closed under $D_4 \times S_3$) and `B1` ($V_4$-$(1,0)$ sector, closed under $D_4 \times \mathbb{Z}_2$) are kept **unified and unsplit across operator weight parity**, coupling $[-6, 6]^2$ 1-body spin-wave operators, short/anchored 2-body operators, $|x|+|y| \le 3$ 3-body trominoes, and nearest-neighbor dimer-paired `I/L/T/S/O` 4-body tetrominoes through shared-site distinct-axis products such as $X_0 (i Y_0 Z_1) + \mathrm{h.c.} = -2 Z_0 Z_1$. From deterministic integer symmetry-sector matrices $W_{f, k} \in \mathbb{Z}^{N_f \times m_k}$ and unpacked lower-triangular integer factors $H_{f, k} \in \mathbb{Z}^{m_k \times r_k}$, `run.py` forms $F_{f, k} = W_{f, k} H_{f, k}$ and exact integer Gram matrices $G_f = \sum_k F_{f, k} F_{f, k}^T \succeq 0$. Because $G_f$ is an explicit sum of integer outer products $v v^T$, $\sum_{i,j} G_f[i,j]\,\omega_L(\widetilde{O}_i^\dagger \widetilde{O}_j) = \sum_{k, r} \omega_L(Y_{f,k,r}^\dagger Y_{f,k,r}) \ge 0$ holds unconditionally.
2. **Five Cluster Reduced-Density-Matrix Positivity Blocks (`RDM_3x3`, `RDM_2x4`, `RDM_CROSS9`, `RDM_DIAG8`, `RDM_SWISS8`):**
   For each $n$-site cluster $C$ ($n \in \{8, 9\}$) and integer Gram matrix $G_C = \sum_k F_{C,k} F_{C,k}^T \succeq 0$ on $\mathbb{R}^{2^n}$, expanding $|v\rangle\langle v|_C$ in the orthonormal $n$-qubit Pauli basis $P_{z_m, x_m} = (-1)^{n_Y/2} Z^{z_m} X^{x_m}$ gives

   $$2^n \sum_{k, r} \omega_L\big(|F_{C,k,\cdot,r}\rangle\langle F_{C,k,\cdot,r}|_C\big) = \mathrm{Tr}(G_C) + \sum_{\substack{(z_m, x_m) \ne (0,0) \\ n_X, n_Y, n_Z \text{ even}}} (-1)^{n_Y/2} \widehat{D}[z_m, x_m]\, z_{\mathrm{oid}(z_m, x_m)} \ge 0,$$

   evaluated via an exact integer Fast Walsh-Hadamard Transform.
3. **Algebraically Verified Global $SU(2)$ and Schwinger-Dyson Ground-State Stationarity Identities:**
   - **$SU(2)$ invariance:** $[H_L, \sum_{r \in \Lambda_L} \sigma_r^z] = 0 \implies \omega_L([\sum_r \sigma_r^z, P_{\mathrm{odd}}]) = 0$ by cyclicity of the trace on $\mathcal{H}_0$.
   - **Schwinger-Dyson stationarity:** $H_L \Pi_0 = \Pi_0 H_L = E_0(L)\Pi_0 \implies \omega_L([4 H_L, A_{\mathrm{chiral}}]) = 0$ identically for every chiral Pauli string $A_{\mathrm{chiral}}$. `run.py` expands $\frac{1}{2i}[4 H_L, A_{\mathrm{chiral}}]$ algebraically from scratch over all nearest-neighbor bonds touching $\mathrm{supp}(A_{\mathrm{chiral}})$ and verifies every resulting term lies in the even sector inside $[-6, 6]^2$. All commutator rules are verified at startup against explicit complex Gaussian-integer Pauli matrices.

Summing all three contributions gives

$$c_{I,\mathrm{int}} + t_{\mathrm{int}}[0]\, z_0 + \sum_{o \ne 0} t_{\mathrm{int}}[o]\, z_o \ge 0.$$

Using $t_{\mathrm{int}}[0] > 0$ (verified explicitly) and $|z_o| \le 1$ for all $o \ne 0$,

$$\frac{E_0(L)}{L^2} = \frac{3}{2} z_0 \ge \frac{-3\big(c_{I,\mathrm{int}} + \sum_{o \ne 0} |t_{\mathrm{int}}[o]|\big)}{2\, t_{\mathrm{int}}[0]} =: \mathrm{lo}_{\mathrm{exact}} \qquad \forall L \ge 25.$$

Taking $L \to \infty$ proves $\epsilon_0 \ge \mathrm{lo}_{\mathrm{exact}} \ge \texttt{lo}$.

---

## 2. Rigorous Infinite-Lattice Variational Upper Bound (`certify_upper_bound`)

For every integer $m \ge 2$, partition $\Lambda_{4m} = (\mathbb{Z}/4m\mathbb{Z})^2$ into $m$ horizontal strips of width $4$ and length $4m$:

1. **Exact right-isometric width-4 MPS strips ($\chi = 12$):** Each strip is prepared in a 2-site-periodic width-4 MPS $|\phi_{4m}\rangle$ with virtual $2S^z$ charges $q_2 = [0^6, (-2)^2, (+2)^2, -4, +4]$, rational column tensors $A_s \in \mathbb{Q}^{\chi \times \chi}$ built by exact Gauss-Jordan inversion of Grassmannian-Cayley blocks $(I_{m_o} + B_{\mathrm{mat}} B_{\mathrm{mat}}^T)^{-1}[I_{m_o} - B_{\mathrm{mat}} B_{\mathrm{mat}}^T \mid -2 B_{\mathrm{mat}}]$, and spin-flipped odd-column tensors $B_s = A_{15 \oplus s}$. `run.py` explicitly checks $\sum_{s=0}^{15} A_s A_s^T = \sum_{s=0}^{15} B_s B_s^T = I_{12}$ over $\mathbb{Z}$.
2. **Two-layer orthogonal seam circuit:** Across each strip boundary $(y=3 \text{ of strip } r,\; y=0 \text{ of strip } r+1 \bmod m)$, apply two staggered layers of $2\times 2$-plaquette $S^z$-conserving rational orthogonal gates $U_1, U_2 \in SO(16) \cap \mathbb{Q}^{16\times 16}$, verified entrywise to satisfy $U_1 U_1^T = U_2 U_2^T = I_{16}$.
3. **Transfer-matrix spectral gap and exact $m \to \infty$ limit:** For the two-column transfer matrix $T_{\mathrm{pair}} = T_A T_B \in \mathbb{Q}^{144 \times 144}$, `run.py` solves for the rational left fixed point $\langle \rho_L | T_{\mathrm{pair}} = \langle \rho_L |$ ($\mathrm{Tr}\,\rho_L = 1$), verifies all $144$ fixed-point equations, verifies $\rho_L = \rho_L^T \succ 0$ via square-root-free rational $L D L^T$ ($D_j > 0$), and checks in exact integer arithmetic that $\gamma_k := \|T_{\mathrm{pair}}^k - |I_{12}\rangle\langle\rho_L|\|_F < 1$ ($k \in \{2, 4\}$). By Frobenius submultiplicativity on $(T_{\mathrm{pair}} - P_\infty)^n = T_{\mathrm{pair}}^n - P_\infty$, $\langle \Psi_{4m} | \Psi_{4m} \rangle = \mathrm{Tr}(T_{\mathrm{pair}}^{2m})^m \to 1$ ($> 0$ for large $m$) and every local bond expectation on $\Lambda_{4m}$ converges exponentially fast as $m \to \infty$ to its $P_\infty = |I_{12}\rangle\langle\rho_L|$ contraction. By the Rayleigh-Ritz variational principle on $\Lambda_{4m}$ and $m \to \infty$, $\epsilon_0 \le \mathrm{hi}_{\mathrm{exact}} \le \texttt{hi}$.

---

## 3. References & Offline Optimization

- **Offline certificate generation:** The width-4 right-isometric MPS and 2-layer seam circuit parameters were optimized offline in `float64` (`PyTorch` / `SciPy` L-BFGS) and quantized to denominator $16384$; the thermodynamic-limit dual SDP certificate was solved offline with `Clarabel.rs` followed by `SciPy` L-BFGS-B / LP multiplier polishing and quantized to $K = 30$-bit integer Cholesky factors. All certified verification inside `run.py` is self-contained in pure arbitrary-precision integer and `fractions.Fraction` arithmetic (`Python 3.12` stdlib + `numpy`, zero floating-point operations).
- **References:**
  1. P. W. Anderson, *Limits on the energy of the antiferromagnetic ground state*, Phys. Rev. **83**, 1260 (1951).
  2. T. Barthel and R. Hübener, *Solving condensed-matter ground-state problems by semidefinite programs*, Phys. Rev. Lett. **108**, 200404 (2012), arXiv:1106.4966.
  3. I. Kull, N. Schuch, B. Dive, and M. Navascués, *Lower bounds on ground-state energies of local Hamiltonians through the renormalization group*, Phys. Rev. X **14**, 021008 (2024), arXiv:2212.03014.
  4. J. Wang, F. M. Surace, I. Frérot, B. Legat, M.-O. Renou, V. Magron, and A. Acín, *Certifying ground-state properties of many-body systems*, Phys. Rev. X **14**, 031006 (2024), arXiv:2310.05844.
  5. J. Wang, T. Jansen, I. Frérot, M.-O. Renou, V. Magron, and A. Acín, *Scalable semidefinite programming bounds for two-dimensional quantum spin systems*, arXiv:2604.01555 (2026).
  6. A. W. Sandvik, *High-precision quantum Monte Carlo study of the 2D Heisenberg antiferromagnet*, arXiv:2601.20189 (2026).
  7. A. Chadha, Z. Wang, P. A. Nosov, M. Scheer, and E. Khalaf, *Rigorous bootstrap proof of Néel order in the 2D Heisenberg antiferromagnet*, arXiv:2611.03241 (2026).

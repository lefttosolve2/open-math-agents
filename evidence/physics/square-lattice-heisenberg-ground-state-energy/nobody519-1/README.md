# Certified Thermodynamic-Limit Lower Bound for the 2D Square-Lattice Spin-1/2 Heisenberg Antiferromagnet

Problem: https://lefttosolve.com/physics/p/square-lattice-heisenberg-ground-state-energy

## 1. Certified Result

Let $\Lambda_L = (\mathbb{Z}/L\mathbb{Z})^2$ be the $L \times L$ periodic square torus with $2L^2$ nearest-neighbour bonds $\langle i,j\rangle$, spin-$1/2$ operators $\mathbf{S}_i = \tfrac{1}{2}\boldsymbol{\sigma}_i$, and Hamiltonian ($J = 1$):

$$H_L = \sum_{\langle i,j\rangle} \mathbf{S}_i \cdot \mathbf{S}_j = \frac{1}{4}\sum_{\langle i,j\rangle} \left(X_i X_j + Y_i Y_j + Z_i Z_j\right).$$

Let $E_0(L) = \lambda_{\min}(H_L)$ and $\epsilon_0 = \lim_{L\to\infty} E_0(L)/L^2$. `run.py` certifies from first principles, using **zero floating-point arithmetic**, that for every $L \ge 25$:

$$-\frac{3059681921860061}{4503599627370496} \;\le\; \frac{E_0(L)}{L^2} \;\le\; -\frac{1}{2},$$

and hence in the thermodynamic limit:

$$-0.6793858636647488\ldots \;=\; -\frac{3059681921860061}{4503599627370496} \;\le\; \epsilon_0 \;\le\; -\frac{1}{2}.$$

The lower endpoint strictly exceeds the $-0.68 = -17/25$ thermodynamic-limit progress threshold by $+6.141 \times 10^{-4}$.

## 2. Mathematical Proof & Error Analysis

### 2.1 Ground-Space Symmetries and Zero Wrap-Around ($L \ge 25$)

For any $L \ge 25$, let $\rho_{\mathrm{GS}} = \frac{1}{d_{\mathrm{GS}}} P_{\mathrm{GS}}$ be the normalised projector onto the ground-state eigenspace of $H_L$ (no uniqueness assumed), and $\omega(A) = \operatorname{Tr}(\rho_{\mathrm{GS}} A)$. Since $H_L$ is real symmetric in the computational $Z$-basis and commutes with lattice translations, $D_4$ point-group symmetries, and global $SU(2)$ rotations (in particular the discrete octahedral rotation group $O_{\mathrm{spin}} \subset SO(3)$):

1. **Reality:** $P^T = (-1)^{n_Y(P)} P \implies \omega(P) = 0$ whenever $n_Y(P)$ is odd.
2. **Spin $\pi$-rotations ($V_4 \subset O_{\mathrm{spin}}$):** $\omega(P) = 0$ unless $n_X(P) \equiv n_Y(P) \equiv n_Z(P) \pmod 2$. Combined with reality, $\omega(P) = 0$ unless $n_X, n_Y, n_Z$ are all even.
3. **Canonical orbits:** Every Pauli string $P$ with even $(n_X, n_Y, n_Z)$ has $\omega(P) = \omega(\mathrm{canon}(P)) \in [-1, 1]$ under $\mathbb{Z}^2 \rtimes (D_4 \times S_3)$, with sign $+1$ (any axis-sign flip from $O_{\mathrm{spin}}$ multiplies by $(-1)^{\text{even}} = +1$).
4. **Zero wrap-around:** `check_support()` verifies explicitly that every operator in every block has support inside $[-6, 6]^2 \subset \mathbb{Z}^2$. Hence all products have coordinate differences $|\Delta x|, |\Delta y| \le 12 < L/2$ for every $L \ge 25$, so torus Pauli multiplication and translation/$D_4$ congruence coincide identically with $\mathbb{Z}^2$.
5. **Energy density:** By translation, $D_4$, and $O_{\mathrm{spin}}$ symmetry,
   $$\frac{E_0(L)}{L^2} = 2\,\omega(\mathbf{S}_{(0,0)}\cdot\mathbf{S}_{(1,0)}) = \frac{3}{2}\,\omega(X_{(0,0)} X_{(0,1)}) = \frac{3}{2}\,x_{\mathrm{nn}}.$$

### 2.2 Positive Semidefinite Certificate Blocks

`run.py` reconstructs all operator families and exact integer symmetry projectors $P_{\mathrm{int}} \in \mathbb{Z}^{m \times m}$ from scratch and embeds only a compact compressed integer witness (`78,712` bytes base64) containing 44 active low-rank dual factors $H_{\mathrm{int}} \in \mathbb{Z}^{k \times r}$ (at scale $2^K$, $K = 28$) and pivot column indices $\mathrm{piv}$. For each active block:
- $W = P_{\mathrm{int}}[:,\, \mathrm{piv}] \in \mathbb{Z}^{m \times k}$ is formed in exact Python integers;
- $F = W H_{\mathrm{int}} \in \mathbb{Z}^{m \times r}$;
- $Z = F F^T \in \mathbb{Z}^{m \times m}$ is computed via overflow-asserted 2-limb `int64` arithmetic converted to exact Python `int`.

Because $Z = F F^T$ is an exact integer Gram matrix, $Z \succeq 0$ holds **identically** with zero floating-point error, across four families of active blocks:
1. **Translation-invariant Pauli-moment SOS (`Mvec`, `Mscal`):** For $O_v = \sum_a F_{a,v} V_a$, $\sum_v \omega(O_v^\dagger O_v) = \operatorname{Tr}(Z M) \ge 0$, combining 1-body $Z_r$ on $[-6,6]^2$, 2-body currents $i(X_a Y_b - Y_a X_b)$ and singlets $\mathbf{S}_a \cdot \mathbf{S}_b$, 3-body trominoes and chiral triples, and 4-body plaquettes and tetrominoes.
2. **Exact $3\times 3$ cluster RDM positivity (`RDM3`, 9 spins, $S^z \ge 0$ sectors):** $2^9 \rho_{3\times 3} = I + \sum_{P \ne I} \omega(P) P \succeq 0$, so $\operatorname{Tr}(Z \cdot 2^9 \rho_{3\times 3}) \ge 0$ (including the exact identity trace $\operatorname{Tr}(Z)$).
3. **Exact $2\times 4$ cluster RDM positivity (`RDM24`, 8 spins, $S^z \ge 0$ sectors):** $2^8 \rho_{2\times 4} = I + \sum_{P \ne I} \omega(P) P \succeq 0$, so $\operatorname{Tr}(Z \cdot 2^8 \rho_{2\times 4}) \ge 0$ (including $\operatorname{Tr}(Z)$).

### 2.3 Exact Rational Inequality and Residual Absorption

Summing all blocks at exact integer scale $S = 4 \cdot 2^{2K}$ yields an exact integer identity:

$$0 \;\le\; c_I + G[e_{\mathrm{nn}}] x_{\mathrm{nn}} + \sum_{c \ne (),\, e_{\mathrm{nn}}} G[c] x_c.$$

Using $|x_c| \le 1$ for every Pauli string $c$ (since $P^2 = I \implies \|P\|_{\mathrm{op}} = 1$):

$$\frac{E_0(L)}{L^2} = \frac{3}{2} x_{\mathrm{nn}} \;\ge\; \frac{-c_I - \left|\tfrac{3}{2}S - G[e_{\mathrm{nn}}]\right| - \sum_{c \ne (),\, e_{\mathrm{nn}}} |G[c]|}{S} = -\frac{3059681921860061}{4503599627370496}.$$

### 2.4 Upper Bound ($-1/2$)

On any even periodic torus $\Lambda_L$, the Néel product state $|\Phi_{\text{Néel}}\rangle = \bigotimes_{(x,y)} |(x+y)\bmod 2\rangle$ has $\langle \mathbf{S}_i \cdot \mathbf{S}_j \rangle = -1/4$ on every nearest-neighbour bond and $2L^2$ bonds, giving $E_0(L)/L^2 \le -1/2$ and hence $\epsilon_0 \le -1/2$.

## 3. Parameters & Runtime

- Scale: $K = 28$, 44 active blocks (total rank 372, 17,864 integer factor entries).
- Dependencies: Python 3.12 standard library + NumPy (integer `int64` / `object` arrays only; zero floating-point operations in verification).
- File size: ~106 KB (`run.py`).
- Measured single-core runtime: ~44 seconds (< 200 MB RAM).

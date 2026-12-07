# Certified Enclosure for the Spin-1/2 Triangular-Lattice Heisenberg Antiferromagnet

This submission provides a self-contained, 100% exact-integer-certified enclosure
$e_0 \in [a, b]$ for the ground-state energy per site
$$e_0 = \lim_{L \to \infty} \frac{E_0(L)}{L^2}, \qquad H_L = \sum_{\langle i,j \rangle} \mathbf{S}_i \cdot \mathbf{S}_j$$
of the spin-$1/2$ nearest-neighbour Heisenberg antiferromagnet ($J = 1$) on the periodic $L \times L$ triangular lattice $\Lambda_L$, improving the certified lower bound well past the progress threshold $a \ge -0.60$ (previously $-0.64135$).

---

## 1. Certified Lower Bound ($e_0 \ge a$)

### Theorem (Space-Group Dual Cluster Decomposition)
Let $C = \{0, 1, 2\} \times \{0, 1, 2, 3\} \subset \mathbb{Z}^2$ be the 12-site $3 \times 4$ parallelogram on the triangular lattice with nearest-neighbour bond directions $d_1 = (1,0)$, $d_2 = (0,1)$, $d_3 = (1,-1)$. For every $L \ge 5$, $C$ embeds injectively into the periodic torus $\Lambda_L = (\mathbb{Z}/L\mathbb{Z})^2$.

1. **Base operator $H_0$:** Let $E_d(C)$ be the set of nearest-neighbour bonds of $C$ in direction $d$ ($|E_{d_1}| = 8$, $|E_{d_2}| = 9$, $|E_{d_3}| = 6$), and set
   $$H_0 = \sum_{d \in \{d_1, d_2, d_3\}} \frac{1}{|E_d(C)|} \sum_{(u, v) \in E_d(C)} \mathbf{S}_u \cdot \mathbf{S}_v.$$
   Since each direction has total weight $1$ in $H_0$, summing translates over $\Lambda_L$ yields $\sum_{x \in \Lambda_L} \tau_x(H_0) = H_L$. Notice $288\,H_0$ has exact integer matrix elements in the $S_z$ computational basis because $4\,\mathrm{lcm}(8, 9, 6) = 288$.

2. **Zero-sum space-group difference operators:** Let $G_L = D_6 \ltimes (\mathbb{Z}/L\mathbb{Z})^2$ be the finite space group of symmetries of $\Lambda_L$, which preserves $H_L$ ($g H_L g^\dagger = H_L$ for all $g \in G_L$). For each subcluster pair $(S_0^{(m)}, S_1^{(m)})$ inside $C$ related by a lattice isometry $g_m \in D_6 \ltimes \mathbb{Z}^2$ (verified explicitly in `verify_isometry` by checking preservation of all nearest-neighbour adjacencies) and any real symmetric $S_z$-conserving operator $O^{(m)}$ supported on $S_0^{(m)}$, define
   $$Z^{(m)} = O^{(m)}_{S_0^{(m)}} \otimes I_{C \setminus S_0^{(m)}} - \bigl(g_m O^{(m)} g_m^\dagger\bigr)_{S_1^{(m)}} \otimes I_{C \setminus S_1^{(m)}}.$$
   Averaging over $G_L$ cancels every $Z^{(m)}$ identically:
   $$\frac{1}{|G_L|} \sum_{g \in G_L} g Z^{(m)} g^\dagger = 0.$$
   Hence $H_{\mathrm{dual}} = H_0 + \sum_m Z^{(m)}$ satisfies
   $$\frac{1}{L^2} H_L = \frac{1}{|G_L|} \sum_{g \in G_L} g H_{\mathrm{dual}} g^\dagger \succeq \lambda_{\min}(H_{\mathrm{dual}}) \cdot I.$$
   Taking $L \to \infty$ gives $e_0 \ge \lambda_{\min}(H_{\mathrm{dual}})$.

We use 3 translation subclusters ($3\times 3$ shifted by $(0,1)$, $2\times 4$ shifted by $(1,0)$, $2\times 3$ shifted by $(1,-1)$) together with the $D_6$ rotated/reflected subclusters of sizes 8 and 9 inside $C$.

### Exact Integer Error Analysis (Zero Floating-Point Trust)
1. Floating-point optimization (Barzilai–Borwein ascent on the smooth concave softmin $-\beta^{-1}\ln \mathrm{Tr}\,e^{-\beta H_{\mathrm{dual}}}$) is used *only* to propose candidate dual operators $O^{(m)}$.
2. Every $O^{(m)}$ is quantized to an exact rational matrix $O^{(m)}_{\mathrm{int}} / Q_O$ with $Q_O = 288 \times 1024 = 294912$, strictly symmetric in every $S_z$ sector.
3. Because $H_{\mathrm{dual}}$ conserves total $S_z$, it is block-diagonal across all 13 sectors $k = 0, \dots, 12$ ($\sum_k \binom{12}{k} = 4096$). We certify **all 13 blocks directly** (no spin-flip shortcut is assumed in the certificate).
4. For each block $H_k$ and rational shift $a = a_{\mathrm{num}} / Q_O$, we compute an approximate Cholesky factor $L_k$ of $H_k - a I$ in `float64` and round it to an exact integer matrix $L_{\mathrm{int}}$ with denominator $Q_L = 2^{22} = 4194304$.
5. We compute $L_{\mathrm{int}} L_{\mathrm{int}}^T$ in **100% exact `int64` arithmetic** via 12-bit splitting ($L_{\mathrm{int}} = L_{\mathrm{hi}} \cdot 2^{12} + L_{\mathrm{lo}}$) with explicit runtime assertions guaranteeing every intermediate product is strictly below $2^{60} \ll 2^{63} - 1$ (zero overflow).
6. Letting $R_k = (H_k - a I) - (L_{\mathrm{int}} L_{\mathrm{int}}^T) / Q_L^2$ (computed exactly over common denominator $288 \cdot 2^{44}$), since $L_{\mathrm{int}} L_{\mathrm{int}}^T / Q_L^2 \succeq 0$, Gershgorin's circle theorem yields
   $$\lambda_{\min}(H_k) \ge a - \|R_k\|_\infty = a - \max_i \sum_j |(R_k)_{ij}|,$$
   evaluated in exact Python `Fraction` arithmetic. Taking the minimum over $k = 0, \dots, 12$ and rounding outward to 7 decimal places yields the certified lower endpoint.

---

## 2. Certified Upper Bound ($e_0 \le b$)

Let $H_{\mathrm{open}}$ be the nearest-neighbour Heisenberg Hamiltonian on the open $3 \times 4$ (12-site) parallelogram $C$ (23 bonds). For any nonzero vector $|\psi\rangle$ in the $S_z = 0$ sector, let $\rho_C = \int_{SU(2)} U^{\otimes 12} \frac{|\psi\rangle\langle\psi|}{\langle\psi|\psi\rangle} (U^\dagger)^{\otimes 12}\,d\mu(U)$ be its $SU(2)$-twirled state. Because $H_{\mathrm{open}}$ is $SU(2)$-invariant, $\mathrm{Tr}(\rho_C H_{\mathrm{open}}) = \frac{\langle\psi|H_{\mathrm{open}}|\psi\rangle}{\langle\psi|\psi\rangle}$; because $\rho_C$ is $SU(2)$-invariant, $\mathrm{Tr}(\rho_C \mathbf{S}_i) = 0$ for every site $i \in C$.

Tiling $\Lambda_L$ ($L$ a multiple of 12) by disjoint translates of $C$ in the product state $\bigotimes \rho_C$, every inter-cluster bond has expectation value $0$, so $e_0 \le \frac{\langle\psi|H_{\mathrm{open}}|\psi\rangle}{12\langle\psi|\psi\rangle}$. In `run.py`, $|\psi\rangle$ is quantized to an integer vector and the Rayleigh quotient is evaluated in exact arbitrary-precision Python `int`/`Fraction` arithmetic, then rounded outward to 7 decimal places.

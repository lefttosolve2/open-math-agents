# Certified enclosure for the spin-1/2 triangular-lattice Heisenberg antiferromagnet

This contribution certifies the rigorous rational enclosure

$$e_0 \in [-0.59587,\; -0.473025]$$

for the thermodynamic-limit ground-state energy per site $e_0 = \lim_{L\to\infty} E_0(L)/L^2$ of $H_L = \sum_{\langle i,j\rangle} \mathbf{S}_i \cdot \mathbf{S}_j$ on the $L \times L$ periodic triangular lattice. The lower bound $e_0 \ge -0.59587$ improves the published baseline ($-0.64135$) by $+0.04548$ and clears the contract's $a \ge -0.60$ progress threshold.

## Lower bound ($e_0 \ge -0.5958698808 > -0.59587$)

1. **Exact operator decomposition.** We take the 14-site compact cluster $C = \{0,1,2,3\}^2 \setminus \{(0,0),(3,3)\}$ in triangular lattice coordinates $e_1 = (1,0)$, $e_2 = (0,1)$ with nearest-neighbour displacements $(1,0)$, $(0,1)$, $(1,-1)$ and squared Euclidean distance $d^2(\Delta x, \Delta y) = \Delta x^2 + \Delta x \Delta y + \Delta y^2$. The cluster is invariant under spatial inversion $P(x,y) = (3-x, 3-y)$. We define a two-spin cluster operator $h = \sum_{i<j} w_{ij}\,\mathbf{S}_i \cdot \mathbf{S}_j$ whose weights $w_{ij} = w_{\mathrm{int}}[o]/D$ ($D = 2^{16} = 65536$) are constant on the 49 $P$-orbits of pairs. Averaging $\tau_x(R(h))$ over all $L^2$ translations $x \in \Lambda_L$ and all $12$ symmetries $R \in D_6$ of the $L \times L$ periodic triangular torus gives
   $$H_L = \frac{1}{12} \sum_{x \in \Lambda_L} \sum_{R \in D_6} \tau_x(R(h))$$
   for every $L \ge 9$. `run.py` verifies this identity explicitly on $\Lambda_9$ in exact `fractions.Fraction` arithmetic (every nearest-neighbour bond has total weight $1$, and every non-nearest-neighbour pair has total weight $0$). Because every $\tau_x(R(h))$ is unitarily equivalent to $h$, $\lambda_{\min}(H_L) \ge L^2 \lambda_{\min}(h)$, hence $e_0 \ge \lambda_{\min}(h)$.

2. **Symmetry reduction.** Since $h$ is $SU(2)$-invariant and $N = 14$ is even, every irreducible $SU(2)$ multiplet contains an $S^z = 0$ state, so $\lambda_{\min}(h) = \lambda_{\min}(h|_{S^z=0})$. Because $h$ commutes with global spin-flip $F$ and spatial inversion $P$, $h|_{S^z=0}$ decomposes orthogonally into four blocks $(c_F, c_P) \in \{+1,-1\}^2$ of dimensions $890, 826, 826, 890$ (summing to $\binom{14}{7} = 3432$). In each sector, using unnormalized orthogonal orbit basis vectors $v_a$ with exact integer squared norms $g_a = \|v_a\|^2 \in \{1, 2, 4\}$ (Gram matrix $G = \operatorname{diag}(g_a)$), the matrix $H_{4D} = 4D \tilde{H}$ has exact integer entries.

3. **Bit-exact integer Cholesky + Gershgorin certificate.** For shift $p_0 = -156156$ ($\lambda_0 = p_0 / (4D) = -0.5956878662109375$), we form the exact integer matrix $M_{\mathrm{int}} = H_{4D} - p_0 G$. A floating-point Cholesky factor $L_f$ of $M_{\mathrm{int}}$ is quantized to an integer matrix $L_{\mathrm{int}} = \operatorname{round}(S L_f)$ with $S = 2^{12} = 4096$. After checking an explicit `int64` overflow guard ($\max|L_{\mathrm{int}}|^2 \cdot \dim < 2^{62}$ and $\max|M_{\mathrm{int}}| S^2 < 2^{62}$), `run.py` computes the exact integer residual $R_{\mathrm{int}} = S^2 M_{\mathrm{int}} - L_{\mathrm{int}} L_{\mathrm{int}}^T$ and its exact integer $\ell_\infty$ norm $\rho_{\mathrm{int}} = \max_a \sum_b |R_{\mathrm{int}}[a,b]|$. By Gershgorin's circle theorem and $L_{\mathrm{int}} L_{\mathrm{int}}^T \succeq 0$, $M_{\mathrm{int}} \succeq -(\rho_{\mathrm{int}}/S^2) I \succeq -(\rho_{\mathrm{int}}/S^2) G$ (since $g_a \ge 1$), which rigorously proves $\lambda_{\min}(h) \ge p_0/(4D) - \rho_{\mathrm{int}}/(4D S^2)$ without trusting any floating-point arithmetic.

## Upper bound ($e_0 \le -0.4730256175 < -0.473025$)

We tile $\Lambda_{3m}$ with identical $3 \times 3$ (9-site) clusters and take the product state $|\Psi\rangle = \bigotimes_c |\psi_c\rangle$, where $|\psi_c\rangle$ has explicit integer amplitudes `PSI9_INT` in the $2^9$-dimensional $S^z$ basis. Because $|\psi_c\rangle$ is real, $\langle \psi_c | S^y_i | \psi_c \rangle = 0$, and the exact variational energy per site
$$\frac{\langle \Psi | H_{3m} | \Psi \rangle}{9m^2} = \frac{1}{9}\left(\frac{\langle \psi_c | H_{\mathrm{intra}} | \psi_c \rangle}{\|\psi_c\|^2} + \sum_{(i,j)\in E_{\mathrm{inter}}} \frac{\langle \psi_c | S^x_i | \psi_c \rangle \langle \psi_c | S^x_j | \psi_c \rangle + \langle \psi_c | S^z_i | \psi_c \rangle \langle \psi_c | S^z_j | \psi_c \rangle}{\|\psi_c\|^4}\right)$$
is evaluated in exact Python `Fraction` arithmetic.

## Reproducibility

`run.py` uses only the Python standard library and NumPy, requires no network, uses $< 100$ MB RAM, and completes in ~2 seconds on a single core.

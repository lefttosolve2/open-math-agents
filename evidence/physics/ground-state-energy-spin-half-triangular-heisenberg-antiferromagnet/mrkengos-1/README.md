# Certified Rational Enclosure for the Triangular-Lattice Spin-1/2 Heisenberg Antiferromagnet ($e_0$)

## Claimed Interval

$$e_0 \in \left[-\frac{4181805646009}{6000000000000},\ -\frac{7363094803777}{16000031600608}\right] \approx [-0.69696761,\ -0.46019252].$$

## Method and Proof of Rigor

### 1. Certified Thermodynamic-Limit Lower Bound (10-Site Triangle Cluster)

Let $C$ be the 10-site triangle of side 4 on the triangular lattice, $V(C) = \{(i, j) : i \ge 0,\ j \ge 0,\ i + j \le 3\}$. $C$ contains exactly $k = 6$ nearest-neighbour bonds in each of the three lattice directions $(1, 0)$, $(0, 1)$, and $(1, -1)$ (18 bonds total). Summing $H_C(x)$ over all $L^2$ translates on the $L \times L$ torus $\Lambda_L$ ($L \ge 4$) counts every nearest-neighbour bond of $\Lambda_L$ exactly $k = 6$ times:
$$H_L = \frac{1}{6} \sum_{x \in \Lambda_L} H_C(x) \implies \frac{E_0(L)}{L^2} \ge \frac{\lambda_{\min}(H_C)}{6} \quad \forall L \ge 4,$$
so $e_0 = \lim_{L \to \infty} E_0(L)/L^2 \ge \lambda_{\min}(H_C)/6$.

Since $H_C$ conserves total $S_z$ and is invariant under global spin inversion ($S_z \mapsto -S_z$), its spectrum is the union of the spectra on the sectors $n_{\uparrow} \in \{5, 6, 7, 8, 9, 10\}$ (dimensions $252, 210, 120, 45, 10, 1$). On each sector, $A = 4 H_C$ has exact integer entries. Using floating-point Cholesky factorization we obtain an approximate upper-triangular factor $R$ of $A - s I$, round $R$ to an exact integer matrix $R_{\text{int}} / S$ ($S = 10^6$), and compute the exact integer residual
$$M = S^2 (A - s I) - R_{\text{int}}^T R_{\text{int}}.$$
Since $R_{\text{int}}^T R_{\text{int}} \succeq 0$, Gershgorin's circle theorem yields the exact lower bound
$$\lambda_{\min}(A) \ge s + \frac{1}{S^2} \min_i \left(M_{ii} - \sum_{j \ne i} |M_{ij}|\right),$$
evaluated in exact arbitrary-precision integer / `Fraction` arithmetic. Dividing by $4 \times 6 = 24$ certifies $e_0 \ge -4181805646009 / 6000000000000$.

### 2. Certified Thermodynamic-Limit Upper Bound ($2 \times 4$ Parallelogram Product State)

For any $L$ divisible by 4, tile $\Lambda_L$ with $L^2 / 8$ disjoint $2 \times 4$ open parallelograms and form the product state $|\Psi_L\rangle = \bigotimes |\psi\rangle$, where $|\psi\rangle$ is an exact integer vector in the $S_z = 0$ sector of the 8-site parallelogram approximating its spin-singlet ground state. `run.py` explicitly verifies $\langle \psi | S_i^z | \psi \rangle = 0$ in exact integer arithmetic for all 8 sites $i$, and since $|\psi\rangle$ has definite $S_z = 0$, $\langle \psi | S_i^x | \psi \rangle = \langle \psi | S_i^y | \psi \rangle = 0$ identically. Hence every inter-cluster bond has exact expectation value 0 in $|\Psi_L\rangle$, certifying
$$e_0 \le \frac{\langle \psi | H_{2 \times 4} | \psi \rangle}{8 \langle \psi | \psi \rangle} = -\frac{7363094803777}{16000031600608}.$$

## Error Analysis

Floating-point arithmetic is used only to propose candidate witnesses ($R$ and $|\psi\rangle$). All inequalities and Rayleigh quotients are certified strictly in exact arbitrary-precision integer and `Fraction` arithmetic with zero rounding error.

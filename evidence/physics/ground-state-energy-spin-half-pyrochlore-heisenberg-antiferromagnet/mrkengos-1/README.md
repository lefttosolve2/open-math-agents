# Certified Rational Enclosure for the Pyrochlore-Lattice Spin-1/2 Heisenberg Antiferromagnet ($e_0$)

## Claimed Interval

$$e_0 \in \left[-\frac{2500055387451}{4000000000000},\ -\frac{1558011427227}{3999996727472}\right] \approx [-0.62501385,\ -0.38950318].$$

Both endpoints strictly improve upon the elementary bounds ($-3/4 = -0.75$ from single-tetrahedron decomposition and $-3/8 = -0.375$ from nearest-neighbour singlet covering) in the thermodynamic limit, and both are certified in 100% exact integer / `fractions.Fraction` arithmetic.

## Method and Proof of Rigor

### 1. Certified Thermodynamic-Limit Lower Bound (7-Site Double-Tetrahedron Cluster)

On the pyrochlore lattice (FCC Bravais lattice with 4 basis sites per unit cell), each unit cell $R$ owns one up-tetrahedron $\{(R,0),(R,1),(R,2),(R,3)\}$ and one down-tetrahedron $\{(R,0),(R-a_1,1),(R-a_2,2),(R-a_3,3)\}$, sharing the corner $(R,0)$. Let $C(R)$ be this 7-site, 12-bond double-tetrahedron. Summing $H_C(R)$ over all $N_{\text{cell}}$ unit cells counts every up-tetrahedron once and every down-tetrahedron once, so
$$H = \sum_R H_C(R) \implies e_0 = \lim \frac{E_0}{4 N_{\text{cell}}} \ge \frac{\lambda_{\min}(H_C)}{4}.$$

Since $H_C$ conserves total $S_z$ and is invariant under global spin inversion, its spectrum is the union of the spectra on $n_{\uparrow} \in \{4, 5, 6, 7\}$ (dimensions $35, 21, 7, 1$). In each sector, $A = 4 H_C$ has exact integer entries. Using floating-point Cholesky factorization we obtain an approximate upper-triangular factor $R$ of $A - s I$, round $R$ to an exact integer matrix $R_{\text{int}} / S$ ($S = 10^6$), and verify the exact integer residual $M = S^2(A - s I) - R_{\text{int}}^T R_{\text{int}}$ via Gershgorin's circle theorem:
$$\lambda_{\min}(A) \ge s + \frac{1}{S^2} \min_i \left(M_{ii} - \sum_{j \ne i} |M_{ij}|\right).$$
Dividing by $4 \times 4 = 16$ certifies $e_0 \ge -2500055387451 / 4000000000000$.

### 2. Certified Thermodynamic-Limit Upper Bound ($2 \times 1 \times 1$ Unit-Cell Patch Product State)

For any even $L$, tile the periodic $L \times L \times L$ FCC supercell with $L^3 / 2$ disjoint $2 \times 1 \times 1$ unit-cell patches (8 sites, 13 internal bonds) and form the product state $|\Psi\rangle = \bigotimes |\psi\rangle$, where $|\psi\rangle$ is an exact integer vector in the $S_z = 0$ sector of the 8-site patch approximating its spin-singlet ground state. `run.py` explicitly verifies $\langle \psi | S_i^z | \psi \rangle = 0$ in exact integer arithmetic for all 8 sites $i$, and since $|\psi\rangle$ has definite $S_z = 0$, $\langle \psi | S_i^x | \psi \rangle = \langle \psi | S_i^y | \psi \rangle = 0$ identically. Hence every inter-patch bond has exact expectation value 0 in $|\Psi\rangle$, certifying
$$e_0 \le \frac{\langle \psi | H_{2 \times 1 \times 1} | \psi \rangle}{8 \langle \psi | \psi \rangle} = -\frac{1558011427227}{3999996727472}.$$

## Error Analysis

Floating-point arithmetic is used only to propose candidate witnesses ($R$ and $|\psi\rangle$). All inequalities, zero-magnetization checks, and Rayleigh quotients are certified strictly in exact arbitrary-precision integer and `Fraction` arithmetic with zero rounding error.

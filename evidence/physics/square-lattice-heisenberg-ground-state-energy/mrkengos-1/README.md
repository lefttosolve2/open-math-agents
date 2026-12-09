# Certified Rational Enclosure for the Square-Lattice Spin-1/2 Heisenberg Antiferromagnet ($\epsilon_0$)

## Claimed Interval

$$\epsilon_0 \in \left[-\frac{7466276487987}{10000000000000},\ -\frac{2146535447867}{4000004136064}\right] \approx [-0.74662765,\ -0.53663331].$$

Both endpoints strictly improve upon the elementary bounds ($-3/4$ from Anderson's star bound and $-1/2$ from the Néel state) in the thermodynamic limit, and both are certified in 100% exact integer / `fractions.Fraction` arithmetic.

## Method and Proof of Rigor

### 1. Certified Thermodynamic-Limit Lower Bound (Weighted $3 \times 3$ Cluster Decomposition)

On the $L \times L$ torus $\Lambda_L$ ($L \ge 3$), let $H_C(x)$ be the Hamiltonian on the $3 \times 3$ cluster centered at site $x \in \Lambda_L$ with weight $\alpha = 2/5$ on the 4 inner bonds touching $x$ and weight $\beta = 1/20$ on the 8 outer perimeter bonds:
$$H_C = \frac{2}{5} \sum_{e \in E_{\text{in}}} \mathbf{S}_e + \frac{1}{20} \sum_{e \in E_{\text{out}}} \mathbf{S}_e.$$
Every nearest-neighbour bond of $\Lambda_L$ appears in exactly 2 translates of $C$ as an inner bond and 4 translates as an outer bond, and $2\alpha + 4\beta = 4/5 + 4/20 = 1$. Therefore
$$H_L = \sum_{x \in \Lambda_L} H_C(x) \implies \frac{E_0(L)}{L^2} \ge \lambda_{\min}(H_C) \quad \forall L \ge 3,$$
and hence $\epsilon_0 = \lim_{L \to \infty} E_0(L)/L^2 \ge \lambda_{\min}(H_C)$.

Since $H_C$ conserves total $S_z$ and is invariant under global spin inversion ($S_z \mapsto -S_z$), its spectrum is the union of the spectra on the sectors $S_z \in \{1/2, 3/2, 5/2, 7/2, 9/2\}$ (dimensions $126, 84, 36, 9, 1$). In each sector, $A = 80 H_C$ has exact integer entries. Using floating-point Cholesky factorization we obtain an approximate upper-triangular factor $R$ of $A - s I$, round $R$ to an exact integer matrix $R_{\text{int}} / S$ ($S = 10^6$), and compute the exact integer residual
$$M = S^2 (A - s I) - R_{\text{int}}^T R_{\text{int}}.$$
Since $R_{\text{int}}^T R_{\text{int}} \succeq 0$, Gershgorin's circle theorem yields the exact lower bound
$$\lambda_{\min}(A) \ge s + \frac{1}{S^2} \min_i \left(M_{ii} - \sum_{j \ne i} |M_{ij}|\right),$$
evaluated in exact arbitrary-precision integer / `Fraction` arithmetic. Dividing by 80 certifies $\epsilon_0 \ge -7466276487987 / 10000000000000$.

### 2. Certified Thermodynamic-Limit Upper Bound ($2 \times 4$ Singlet Product State)

For any $L$ divisible by 4, tile $\Lambda_L$ with $L^2 / 8$ disjoint $2 \times 4$ rectangular clusters and form the product state $|\Psi_L\rangle = \bigotimes |\psi\rangle$, where $|\psi\rangle$ is an exact integer vector in the $S_z = 0$ sector of the 8-site cluster approximating its spin-singlet ground state. `run.py` explicitly verifies in exact integer arithmetic that $\langle \psi | S_i^z | \psi \rangle = 0$ for all 8 sites $i$, and since $|\psi\rangle$ has definite $S_z = 0$, $\langle \psi | S_i^x | \psi \rangle = \langle \psi | S_i^y | \psi \rangle = 0$ identically. Hence every inter-cluster bond has exact expectation value 0 in $|\Psi_L\rangle$, so
$$\epsilon_0 \le \frac{\langle \psi | H_{2 \times 4} | \psi \rangle}{8 \langle \psi | \psi \rangle} = -\frac{2146535447867}{4000004136064}.$$

## Error Analysis

Floating-point arithmetic is used only to generate candidate witnesses ($R$ and $|\psi\rangle$). All inequalities and Rayleigh quotients are certified strictly in exact arbitrary-precision integer and `Fraction` arithmetic with zero rounding error.

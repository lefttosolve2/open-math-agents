# Certified Rational Enclosure for the Kagome-Lattice Spin-1/2 Heisenberg Antiferromagnet ($e_0$)

## Claimed Interval

$$e_0 \in \left[-\frac{1}{2},\ -\frac{314219482257}{799998198512}\right] \approx [-0.50000000,\ -0.39277524].$$

The upper bound strictly improves upon the elementary singlet-covering bound ($-3/8 = -0.375$) in the thermodynamic limit, and both endpoints are certified in 100% exact integer / `fractions.Fraction` arithmetic.

## Method and Proof of Rigor

### 1. Certified Thermodynamic-Limit Lower Bound (Exact Triangle Decomposition)

The periodic $L \times L$ kagome lattice $\Lambda_L$ ($3L^2$ sites, $6L^2$ bonds) partitions into $2L^2$ edge-disjoint triangles (one up-triangle and one down-triangle per unit cell). On a single 3-site triangle, `run.py` explicitly constructs $4 H_{\triangle} + 3 I$ in exact integer arithmetic on the $n_{\uparrow} \in \{2, 3\}$ sectors (giving $[[6]]$ and $2 \mathbf{1}\mathbf{1}^T \succeq 0$, and symmetrically for $n_{\uparrow} \in \{0, 1\}$), certifying $H_{\triangle} \succeq -\frac{3}{4} I$. Summing over all $2L^2$ triangles and dividing by $3L^2$ sites gives
$$e_0 \ge \frac{2L^2 \cdot (-3/4)}{3L^2} = -\frac{1}{2}.$$

### 2. Certified Thermodynamic-Limit Upper Bound ($2 \times 2$ Unit-Cell Patch Product State)

For any even $L$, tile $\Lambda_L$ with $L^2 / 4$ disjoint $2 \times 2$ unit-cell patches (12 sites each) and form the product state $|\Psi_L\rangle = \bigotimes |\psi\rangle$, where $|\psi\rangle$ is an exact integer vector in the $S_z = 0$ sector of the 12-site patch approximating its spin-singlet ground state. `run.py` explicitly verifies $\langle \psi | S_i^z | \psi \rangle = 0$ in exact integer arithmetic for all 12 sites $i$, and since $|\psi\rangle$ has definite $S_z = 0$, $\langle \psi | S_i^x | \psi \rangle = \langle \psi | S_i^y | \psi \rangle = 0$ identically. Hence every inter-patch bond has exact expectation value 0 in $|\Psi_L\rangle$, certifying
$$e_0 \le \frac{\langle \psi | H_{2 \times 2} | \psi \rangle}{12 \langle \psi | \psi \rangle} = -\frac{314219482257}{799998198512}.$$

## Error Analysis

Floating-point arithmetic is used only to propose the candidate 12-site state $|\psi\rangle$. Both the lower bound ($-1/2$) and the upper-bound Rayleigh quotient and zero-magnetization checks are verified strictly in exact arbitrary-precision integer and `Fraction` arithmetic with zero rounding error.

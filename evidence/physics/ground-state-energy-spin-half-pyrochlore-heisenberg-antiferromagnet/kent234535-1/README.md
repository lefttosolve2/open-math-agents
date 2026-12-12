# Certified Upper Bound $e_0 \le -0.473118$ for the Spin-1/2 Pyrochlore Heisenberg Antiferromagnet

## Result

We rigorously certify that the ground-state energy per site $e_0$ of the nearest-neighbor spin-$1/2$ Heisenberg antiferromagnet ($J = 1$) on the 3D pyrochlore lattice satisfies
$$e_0 \in \left[-\frac{3}{4},\; -0.473118\right],$$
via the exact rational variational upper bound
$$e_0 \le -\frac{4632050537}{9790463250} \approx -0.473118627660.$$
This strictly improves the previously listed best proved upper bound $e_0 \le -(2 + \sqrt{13})/12 \approx -0.46712927$ (bare 6-site hard-hexagon singlet product state) by $\approx 0.00599$ per site, closing $\approx 26.8\%$ of the gap toward the uncertified variational estimate $-0.489472(8)$.

## Mathematical Proof Outline

1. **Lattice and Hamiltonian.** We represent the 3D pyrochlore lattice $\mathcal{L}$ in integer Cartesian coordinates via the FCC primitive vectors $a_1 = (0,2,2)$, $a_2 = (2,0,2)$, $a_3 = (2,2,0)$ and 4-site basis $b_0 = (0,0,0)$, $b_1 = (0,1,1)$, $b_2 = (1,0,1)$, $b_3 = (1,1,0)$. Nearest-neighbor pairs $\langle i, j \rangle$ are precisely pairs at squared Euclidean distance $d^2 = 2$, giving coordination number $6$ (3 bonds and $1/2$ tetrahedron per site). The finite-volume Hamiltonian is $H_\Lambda = \sum_{\langle i,j \rangle \subset \Lambda} \vec{S}_i \cdot \vec{S}_j$ with $\vec{S}_i^2 = 3/4$.

2. **Exact 3D periodic tiling by 24 congruent 18-site clusters.** Inside the 48-site FCC supercell $M_{\text{base}} = \begin{pmatrix} 1 & 0 & 2 \\ 0 & 2 & 0 \\ 0 & 0 & 6 \end{pmatrix}$ ($\det = 12$), `run.py` constructs an exact disjoint covering by 8 planar 6-edge hexagons $H_0, \dots, H_7$ lying in $\{111\}$ planes. These 8 hexagons organize into 4 alternating 1D chains—$(H_0, H_1)$ and $(H_2, H_3)$ along $L_2$, and $(H_4, H_5)$ and $(H_6, H_7)$ along $-2L_1 + L_3$—with 4 nearest-neighbor bonds connecting each consecutive pair of hexagons. Passing to the index-9 supercell $M_{\text{big}} = \mathrm{diag}(1,3,3) M_{\text{base}} = \begin{pmatrix} 1 & 0 & 2 \\ 0 & 6 & 0 \\ 0 & 0 & 18 \end{pmatrix}$ ($\det = 108$, $432$ sites), every chain has period 6 hexagons and is partitioned into disjoint 3-hexagon (18-site) segments. `run.py` programmatically verifies that:
   - all 24 clusters $C_0, \dots, C_{23}$ consist of valid pyrochlore sites,
   - they cover all $432 / 432$ cosets of $\mathcal{L}$ modulo $M_{\text{big}}$ with zero overlaps and zero gaps, so their translates $\{C_a + \vec{R} : 0 \le a < 24,\; \vec{R} \in \Lambda_{\text{big}}\}$ bijectively partition the entire infinite pyrochlore lattice,
   - every $C_a$ has 18 sites and 26 intra-cluster nearest-neighbor bonds ($d^2 = 2$), and admits an explicitly verified graph isomorphism $\phi_a : C_0 \xrightarrow{\sim} C_a$.

3. **Exact vanishing of inter-cluster bond expectations.** On the canonical 18-site cluster $C_0$, `run.py` constructs an explicit nonzero integer vector $|\psi_0\rangle$ in the $S^z_{\text{tot}} = 0$ computational basis ($\dim = \binom{18}{9} = 48620$) and verifies in exact integer arithmetic that $X^{\otimes 18} |\psi_0\rangle = -|\psi_0\rangle$, where $X^{\otimes 18}$ is the global spin-flip operator. Consequently, for every site $i \in C_0$:
   - $\langle \psi_0 | S_i^x | \psi_0 \rangle = \langle \psi_0 | S_i^y | \psi_0 \rangle = 0$ (since $S_i^\pm$ shifts $S^z_{\text{tot}}$ by $\pm 1$),
   - $\langle \psi_0 | S_i^z | \psi_0 \rangle = \langle \psi_0 | X^{\otimes 18} S_i^z X^{\otimes 18} | \psi_0 \rangle = -\langle \psi_0 | S_i^z | \psi_0 \rangle = 0$.

   Transporting $|\psi_0\rangle$ to every cluster $C_a + \vec{R}$ via $\phi_a$ and forming the tensor-product state $|\Psi_N\rangle = \bigotimes_{C \subset \Lambda_N} |\psi_C\rangle$ on the van Hove sequence of $N \times N \times N$ supercell domains $\Lambda_N$ ($|\Lambda_N| = 432 N^3$), every inter-cluster bond $\langle i, j \rangle$ satisfies $\langle \Psi_N | \vec{S}_i \cdot \vec{S}_j | \Psi_N \rangle = \vec{0} \cdot \vec{0} = 0$, with zero boundary correction.

4. **Exact integer Rayleigh quotient.** `run.py` uses deterministic Lanczos solely as an untrusted oracle to find a good vector, quantizes it to exact integers in $[-10000, 10000]$, and evaluates the integer quadratic forms $\langle \psi_0 | 4 H_{C_0} | \psi_0 \rangle$ and $4 \cdot 18 \langle \psi_0 | \psi_0 \rangle$ with verified overflow safety and exact `fractions.Fraction` arithmetic. By the Rayleigh–Ritz variational principle and the van Hove thermodynamic limit,
   $$e_0 \le \frac{\langle \psi_0 | 4 H_{C_0} | \psi_0 \rangle}{72 \langle \psi_0 | \psi_0 \rangle} = -\frac{4632050537}{9790463250} < -0.473118.$$
   Combined with the elementary lower bound $e_0 \ge -3/4$ (from the decomposition into corner-sharing tetrahedra, each with minimum energy $-3/2$ and density $1/2$ per site), this rigorously certifies $e_0 \in [-3/4, -0.473118]$.

## Verification

- Runs offline under `python3 -I run.py` in ~10 seconds using only Python standard library and `numpy==2.2.6`.
- Validated with `tools/physics_claim.py` and `tools/physics_evidence_check.py`.

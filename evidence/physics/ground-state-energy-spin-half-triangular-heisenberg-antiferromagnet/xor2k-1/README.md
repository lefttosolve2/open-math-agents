# Certified Ground-State Energy Enclosure for the Spin-1/2 Triangular Heisenberg Antiferromagnet

## Claim
$$e_0 \in \left[-\frac{119}{200},\; -\frac{7}{16}\right] = [-0.595,\; -0.4375]$$

The lower endpoint $a = -119/200 = -0.595$ strictly surpasses both the published Anderson-cluster bound ($-0.64135$, 21-site triangle) and the problem's progress threshold ($a \ge -0.60$).

## Lower Bound Proof ($e_0 \ge -119/200 = -0.595$)

### 1. Exact Lattice Decomposition with Zero-Sum 2-Body and 4-Body Operators
Let $\Lambda_L$ be the periodic $L \times L$ triangular lattice ($L \ge 10$, with basis vectors $e_1 = (1,0)$, $e_2 = (0,1)$ at angle $60^\circ$, squared distance $d^2((x,y),(x',y')) = \Delta x^2 + \Delta x \Delta y + \Delta y^2$, and dihedral symmetry group $D_6$ of order $12$). Let $C_{13} = \{(x,y) \in \mathbb{Z}^2 : x^2 + xy + y^2 \le 3\}$ be the $D_6$-symmetric 13-site cluster (the origin plus the 6 nearest neighbors at $r^2 = 1$ and the 6 next-nearest neighbors at $r^2 = 3$).

We define a $D_6$-invariant cluster Hamiltonian on $C_{13}$:
$$H_C = \sum_{\{i,j\} \subset C_{13}} w_{ij}\, \mathbf{S}_i \cdot \mathbf{S}_j + \sum_{\{e_1, e_2\} \text{ disjoint}} w_{e_1, e_2}\, (\mathbf{S}_{i_1} \cdot \mathbf{S}_{j_1})(\mathbf{S}_{i_2} \cdot \mathbf{S}_{j_2}),$$
with exact rational coefficients (`fractions.Fraction`, common denominator dividing $10000 \times 12$) satisfying:
1. **Nearest-neighbor sum:** $\sum_{d^2(i,j)=1} w_{ij} = 3$.
2. **Zero-sum longer-range 2-body terms:** $\sum_{d^2(i,j)=D} w_{ij} = 0$ for every $D > 1$ ($D \in \{3, 4\}$).
3. **Zero-sum disjoint 4-body terms:** Grouping disjoint unordered pairs of edges $\{e_1, e_2\}$ (each with $d^2 \in \{1, 3, 4\}$) into congruence classes under the full lattice symmetry group $\Lambda \rtimes D_6$, $\sum_{\{e_1, e_2\} \in \tau} w_{e_1, e_2} = 0$ for every congruence class $\tau$.

For every $L \ge 10$, $C_{13}$ embeds injectively into $\Lambda_L$. By translational and $D_6$ invariance, every nearest-neighbor bond on $\Lambda_L$ appears equally often across the $12 L^2$ placements $\{g(C_{13}) + r : g \in D_6,\, r \in \Lambda_L\}$, with total weight $12 L^2 \cdot 3 / (3 L^2) = 12$. Similarly, every distance-$D$ pair ($D > 1$) and every disjoint 4-spin configuration of congruence class $\tau$ receives total weight $0$. Therefore, as an exact operator identity on $(\mathbb{C}^2)^{\otimes L^2}$:
$$H_L = \frac{1}{12} \sum_{r \in \Lambda_L} \sum_{g \in D_6} H_{g(C_{13}) + r}.$$
Hence if $H_C - a I \succeq 0$ on $(\mathbb{C}^2)^{\otimes 13}$, then $H_L \succeq a L^2 I$ for all $L \ge 10$, so $e_0 = \lim_{L \to \infty} E_0(L)/L^2 \ge a$.

### 2. Exact Integer Certification of $H_C - a I \succeq 0$ on All $2^{13} = 8192$ States
- Because every term in $H_C$ is $SU(2)$-invariant, $H_C$ preserves total $S_z$ (number of up-spins $n_\uparrow \in \{0, \dots, 13\}$) and commutes with global spin flip $\bigotimes_{i=1}^{13} \sigma_i^x$, which maps $n_\uparrow \leftrightarrow 13 - n_\uparrow$. Thus checking $n_\uparrow \in \{0, 1, 2, 3, 4, 5, 6\}$ certifies the entire $2^{13}$-dimensional Hilbert space.
- Scaling by $Q = 1\,920\,000$ produces an exact integer symmetric matrix $M = Q(H_C - a I)$ in each $n_\uparrow$ sector.
- Because $H_C$ is $D_6$-invariant, it commutes with the commuting involutions $g_1: (x,y) \mapsto (-x,-y)$ ($180^\circ$ rotation) and $g_2: (x,y) \mapsto (y,x)$ (reflection), forming $Z_2 \times Z_2$. `run.py` builds the 4 exact integer character bases $B_\chi$ ($\chi \in \{\pm 1\}^2$), explicitly verifies exact orthogonality ($B_{\chi}^T B_{\chi'} = 0$ for $\chi \ne \chi'$, $\sum_\chi \text{cols}(B_\chi) = \dim$), and explicitly verifies exact zero cross-block coupling ($B_\chi^T M B_{\chi'} = 0$).
- For each exact integer diagonal block $A_{\text{int}} = B_\chi^T M B_\chi$ (largest size $454 \times 454$), `run.py` computes an untrusted floating-point Cholesky hint, rounds it to an exact integer matrix $L_{\text{int}}$ at scale $S = 4096$, checks explicit `int64` non-overflow bounds ($< 2^{62}$), and verifies in exact integer arithmetic that the residual
  $$R := S^2 A_{\text{int}} - L_{\text{int}} L_{\text{int}}^T$$
  is strictly diagonally dominant ($R_{ii} > \sum_{j \ne i} |R_{ij}|$ for every row $i$, summed in Python arbitrary-precision `int`). By Gershgorin's circle theorem $R \succ 0$, and $L_{\text{int}} L_{\text{int}}^T \succeq 0$, so $A_{\text{int}} \succ 0$ with zero floating-point trust.

## Upper Bound Proof ($e_0 \le -7/16 = -0.4375$)
Tile the triangular lattice with disjoint 4-site $2 \times 2$ rhombi (each containing 5 nearest-neighbor bonds: 4 outer edges and 1 short diagonal) and place each rhombus in its exact $SU(2)$-singlet state (coupling the short-diagonal pair into spin-1 and the opposite corner pair into spin-1, then to total spin $S_{\text{tot}} = 0$). `run.py` verifies in exact `Fraction` arithmetic that $S_{\text{tot}}^2 |\psi\rangle = 0$ (hence $\langle \psi | \mathbf{S}_i | \psi \rangle = 0$ for every site $i$ by rotational invariance, so all inter-rhombus bonds have zero expectation value) and $\langle \psi | H_{\text{rhombus}} | \psi \rangle / \langle \psi | \psi \rangle = -7/4$, certifying $e_0 \le (-7/4)/4 = -7/16$.

## Verification
`run.py` uses only Python's standard library and `numpy` (no `scipy`), verifies all exact rational sum rules, exact $D_6$ symmetry, exact block decomposition, exact Gershgorin-Cholesky positivity across all 7 $S_z$ sectors, and the exact 4-site singlet upper bound, and prints `{"interval": ["-119/200", "-7/16"]}`.

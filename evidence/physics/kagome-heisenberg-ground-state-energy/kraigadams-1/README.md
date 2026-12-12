# Certified Lower Bound for the Spin-1/2 Kagome Heisenberg Antiferromagnet

This submission certifies the rigorous thermodynamic-limit ground-state energy enclosure

$$-\frac{45165}{100000} = -0.45165 \le e_0 \le -\frac{3}{8} = -0.375$$

for the nearest-neighbour spin-$1/2$ Heisenberg antiferromagnet on the kagome lattice:

$$H_L = \sum_{\langle i, j \rangle} \mathbf{S}_i \cdot \mathbf{S}_j, \qquad \mathbf{S}_i = \frac{1}{2}\boldsymbol{\sigma}_i, \qquad J = 1, \qquad e_0 = \lim_{L \to \infty} \frac{E_0(L)}{3L^2}.$$

This improves the Misguich–Bernu (2005) 24-site cluster bound ($-0.454976$) by $+0.003326$.

## Method and Rigorous Certificate

1. **Cluster and Operator Algebra (`Star16`):**
   We place the kagome lattice in axial triangular coordinates $(x, y) \in \mathbb{Z}^2 \setminus (2\mathbb{Z})^2$ with squared triangular norm $x^2 + xy + y^2$ (nearest-neighbour bonds have squared length $1$, two bonds per site, six per $(2\mathbb{Z})^2$ unit cell). We use the 16-site $D_2$-symmetric star cluster `Star16` (central 12-site hexagram plus four outer triangle tips, with $|\operatorname{Aut}(C)| = 4$ under the lattice space group $p6m = (2\mathbb{Z})^2 \rtimes D_6$).

2. **Exact Integer $p6m$ Decomposition Identity:**
   Using the spin-exchange identity $\mathbf{S}_i \cdot \mathbf{S}_j = \frac{1}{2} P_{ij} - \frac{1}{4}$, the Hamiltonian per site on any periodic $L \times L$ torus $\Lambda_L$ ($N = 3L^2$ sites, $2N$ nearest-neighbour bonds, $|\Gamma_L| = 12L^2 = 4N$ group elements) satisfies
   $$\frac{H_L}{N} = -\frac{1}{2} + \frac{1}{2N} \sum_{\langle i,j \rangle} P_{ij}.$$
   We expand a cluster operator $K_C = \sum_O n_O \sum_{w \in O} P_w$ over $2{,}109$ $\operatorname{Aut}(C)$-orbits of disjoint swap products (all 1- and 2-swaps, bounded 3- and 4-swaps, and 5- and 6-NN matchings) spanning $748$ $p6m$-equivalence classes with exact integer weights $n_O \in \mathbb{Z}$ over denominator $D = 2^{26} = 67{,}108{,}864$. Summing over $\Gamma_L$ yields
   $$\sum_{\gamma \in \Gamma_L} \gamma \cdot K_C = 2 D \sum_{\langle i,j \rangle} P_{ij},$$
   because every non-nearest-neighbour $p6m$-orbit cancels identically to $0$ in exact integer arithmetic, while the nearest-neighbour bond orbit has stabilizer size $2$ and sums to $D$. Hence
   $$\frac{H_L}{N} = -\frac{1}{2} + \frac{1}{4 N D} \sum_{\gamma \in \Gamma_L} \gamma \cdot K_C \ge -\frac{1}{2} + \frac{\lambda_{\min}(K_C)}{D}.$$

3. **$SU(2)$ and Spatial Symmetry Reduction (8 Sectors):**
   Every swap word commutes with total spin $\mathbf{S}_{\text{tot}}$. Because $N_C = 16$ is even, every $SU(2)$ multiplet has an $S^z_{\text{tot}} = 0$ weight vector, so $\lambda_{\min}(K_C)$ on $(\mathbb{C}^2)^{\otimes 16}$ equals its minimum eigenvalue on the $S^z = 0$ subspace ($n_\uparrow = 8$, dimension $\binom{16}{8} = 12{,}870$).
   We further block-diagonalize under the commuting order-8 symmetry group $G_C = \operatorname{Aut}(C) \times \{I, F\}$ (where $F$ is global spin flip $\uparrow \leftrightarrow \downarrow$), decomposing the $12{,}870$-dimensional space into 8 one-dimensional character sectors of dimensions $1667, 1568, 1632, 1568, 1603, 1632, 1568, 1632$. In each sector $\chi$, we construct the exact integer congruence matrix
   $$J^{(\chi)} = \operatorname{diag}(s)^{1/2} \left( H^{(\chi)} - A_{\text{int}} I \right) \operatorname{diag}(s)^{1/2} \in \mathbb{Z}^{d_\chi \times d_\chi},$$
   where $s_r = |\operatorname{Stab}_{G_C}(r)| \in \{1, 2, 4, 8\}$ and $A_{\text{int}} = 3{,}245{,}380$. By Sylvester's law of inertia, $J^{(\chi)} \succ 0$ implies $H^{(\chi)} \succ A_{\text{int}} I$.

4. **Zero-Floating-Point-Trust Positivity Proof:**
   To certify $J^{(\chi)} \succ 0$ without trusting floating-point arithmetic, float64 Cholesky is used solely as an untrusted oracle to suggest an integer lower-triangular factor $Z = \lfloor 2^{20} L_{\text{flt}} \rceil$. Each $Z$ is split into three signed base-$2^{12}$ limbs ($|Z_a| \le 2048$) so every matrix product $Z_a Z_b^T$ has magnitude $< 2^{33} \ll 2^{53}$ (exact in IEEE-754 float64, checked integer-valued), and the residual
   $$R = 2^{40} J^{(\chi)} - Z Z^T$$
   is accumulated in exact 2-word signed radix-$2^{30}$ `int64` arithmetic with strict overflow assertions ($< 2^{62}$) and verified symmetric with strictly positive integer Gershgorin margins $\min_i \left(R_{ii} - \sum_{j \ne i} |R_{ij}|\right) > 0$ on all 8 sectors. Therefore $2^{40} J^{(\chi)} = Z Z^T + R \succ 0$.

5. **Exact Rational Comparison and Upper Bound:**
   With $A_{\text{int}} = 3{,}245{,}380$ and $D = 2^{26}$,
   $$e_0 \ge \frac{3{,}245{,}380}{67{,}108{,}864} - \frac{1}{2} = -\frac{30{,}309{,}052}{67{,}108{,}864} \approx -0.45164007 > -0.45165.$$
   The upper bound $e_0 \le -3/8$ follows from a nearest-neighbour dimer singlet covering ($1/2$ singlet per site at energy $-3/4$ each, inter-dimer bonds having expectation $0$).

## Verification

Running `python3 -I run.py` locally certifies all 8 sectors in ~5.7 s (minimum integer Gershgorin margin $9.58 \times 10^{14}$) and prints:

```json
{"interval": ["-0.45165", "-3/8"]}
```

All three local contract checks pass (`tools/physics_evidence_check.py`, `python3 -I run.py`, and `tools/physics_claim.py`).

## Credits and References

- Dual spectral bundle optimization and certificate generation built using `Antigravity` (`gemini-3.1-pro`) with exact Clarabel / integer arithmetic.
- Problem statement and prior literature: Misguich & Bernu, *Phys. Rev. B* 71 (2005), arXiv:cond-mat/0407277; Yan, Huse & White, *Science* (2011), arXiv:1011.6114; Xu et al., arXiv:2606.03836 (2026).

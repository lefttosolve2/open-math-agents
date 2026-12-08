# Certified Upper Bound on the Dimer-Singlet Phase Boundary of the Shastry-Sutherland Model

We prove the rigorous enclosure
$$g_d \in \left[\frac{1}{2},\; 0.7019074\right]$$
for the spin-1/2 Shastry-Sutherland antiferromagnet
$$H(g) = \sum_{\langle i,j\rangle \in E_{\mathrm{dim}}} \mathbf{S}_i \cdot \mathbf{S}_j + g \sum_{\langle i,j\rangle \in E_{\mathrm{sq}}} \mathbf{S}_i \cdot \mathbf{S}_j,$$
improving the published rigorous upper bound $g_d \le 0.7050$ of Löw and Müller-Hartmann (2001) by more than $0.00309$.

Every step of the verification in `run.py` uses pure Python standard-library exact integer and `fractions.Fraction` arithmetic, with zero floating-point operations.

## 1. Lattice Convention and Tiling

On $\mathbb{Z}^2$:
- Square bonds $E_{\mathrm{sq}}$ connect $(x,y)$ to $(x+1,y)$ and $(x,y+1)$ (degree 4 per site; 2 square bonds per site).
- Orthogonal dimer bonds $E_{\mathrm{dim}}$ lie on alternating plaquettes with $x + y \equiv 0 \pmod 2$:
  - if $x$ is even, the diagonal connects $(x,y)$ to $(x+1,y+1)$;
  - if $x$ is odd, the diagonal connects $(x+1,y)$ to $(x,y+1)$.
  Every site belongs to exactly one dimer ($1/2$ dimer per site).

Let $C = \{0,1,\dots,7\} \times \{1,2,\dots,8\}$ ($L_x = L_y = 8$, $N = 64$ sites). Because $L_x$ and $L_y$ are even, translating $C$ by $(8m, 8n)$ for $(m,n) \in \mathbb{Z}^2$ partitions $\mathbb{Z}^2$ into pairwise disjoint clusters $C_{m,n}$ and preserves both $E_{\mathrm{sq}}$ and $E_{\mathrm{dim}}$ identically. The vertical shift $y_0 = 1$ places $C$ as a $4 \times 4$ array of $2 \times 2$ empty (non-dimer) plaquettes, minimizing the frustration of open boundary cuts.

## 2. Proof of the Upper Bound ($g_d \le 0.7019074$)

On a single cluster $C$, `run.py` decodes an explicit non-zero finite vector $|\psi_C\rangle \in (\mathbb{C}^2)^{\otimes 64}$ represented as an open-boundary Matrix Product State (MPS) with exact signed 8-bit integer entries and maximum bond dimension $D = 112$. The virtual bonds carry $U(1)$ quantum numbers $q = 2 S^z_{\mathrm{left}} \in \mathbb{Z}$ with boundary charges $q_0 = \{0: 1\}$ and $q_{64} = \{0: 1\}$, and each site tensor maps $(s = \uparrow, q_L) \mapsto q_L + 1$ and $(s = \downarrow, q_L) \mapsto q_L - 1$. Consequently:
1. $S^z_{\mathrm{tot}} |\psi_C\rangle = 0$ holds structurally (and `run.py` independently verifies $\sum_{i \in C} \langle \psi_C | 2 S^z_i | \psi_C \rangle = 0$).
2. Because $S^x_i$ and $S^y_i$ change $S^z_{\mathrm{tot}}$ by $\pm 1$, we have $\langle \psi_C | S^x_i | \psi_C \rangle = \langle \psi_C | S^y_i | \psi_C \rangle = 0$ identically for every site $i \in C$.

For any integer $K \ge 2$, consider the periodic $8K \times 8K$ torus $\Lambda_K$ partitioned into $K^2$ disjoint translates $C_{m,n}$ ($0 \le m, n < K$), and form the product state
$$|\Psi_K\rangle = \bigotimes_{m=0}^{K-1}\bigotimes_{n=0}^{K-1} |\psi_{C_{m,n}}\rangle.$$
Because $K \ge 2$, every bond of $\Lambda_K$ either lies strictly inside one cluster $C_{m,n}$ (intra-cluster) or connects two strictly distinct clusters $C_{m,n} \ne C_{m',n'}$ (inter-cluster; verified explicitly in `build_lattice_and_verify_tiling()`). For any inter-cluster bond $\langle i, j \rangle$ with base-cluster representatives $\bar i, \bar j \in C$, the product structure and $\langle S^x \rangle = \langle S^y \rangle = 0$ give the exact identity
$$\frac{\langle \Psi_K | \mathbf{S}_i \cdot \mathbf{S}_j | \Psi_K \rangle}{\langle \Psi_K | \Psi_K \rangle} = \langle S^z_{\bar i} \rangle_C \langle S^z_{\bar j} \rangle_C.$$
Therefore, for every $K \ge 2$, the exact energy per site of $|\Psi_K\rangle$ on $\Lambda_K$ is independent of $K$:
$$e_\Psi(g) = e_{\mathrm{dim}} + g\, e_{\mathrm{sq}},$$
where
$$e_{\mathrm{dim}} = \frac{1}{N} \left( \sum_{\langle i,j\rangle \in E_{\mathrm{dim}}^{\mathrm{intra}}} \langle \mathbf{S}_i \cdot \mathbf{S}_j \rangle_C + \sum_{\langle \bar i,\bar j\rangle \in E_{\mathrm{dim}}^{\mathrm{inter}}} \langle S^z_{\bar i} \rangle_C \langle S^z_{\bar j} \rangle_C \right),$$
$$e_{\mathrm{sq}} = \frac{1}{N} \left( \sum_{\langle i,j\rangle \in E_{\mathrm{sq}}^{\mathrm{intra}}} \langle \mathbf{S}_i \cdot \mathbf{S}_j \rangle_C + \sum_{\langle \bar i,\bar j\rangle \in E_{\mathrm{sq}}^{\mathrm{inter}}} \langle S^z_{\bar i} \rangle_C \langle S^z_{\bar j} \rangle_C \right).$$
By the Rayleigh-Ritz variational principle on $\Lambda_K$ and taking $K \to \infty$, the thermodynamic-limit ground-state energy per site satisfies
$$e_0(g) \le e_{\mathrm{dim}} + g\, e_{\mathrm{sq}} \qquad \forall g \ge 0.$$
In `run.py`, exact integer MPS contractions compute $\|\psi_C\|^2 > 0$, all intra-cluster correlators $4\langle \mathbf{S}_i \cdot \mathbf{S}_j \rangle_C \|\psi_C\|^2$, and all local magnetizations $\langle 2 S^z_i \rangle_C \|\psi_C\|^2$, yielding exact rationals $e_{\mathrm{dim}} \approx +0.0142105345$ and $e_{\mathrm{sq}} \approx -0.5545041822 < 0$. Setting
$$g_* = \frac{-3/8 - e_{\mathrm{dim}}}{e_{\mathrm{sq}}} \approx 0.7019073021,$$
we have $e_0(g) \le e_{\mathrm{dim}} + g\, e_{\mathrm{sq}} < -3/8$ for every $g > g_*$, which proves $g_d \le g_* \le 0.7019074$.

## 3. Proof of the Lower Bound ($g_d \ge 1/2$)

Following Shastry and Sutherland (1981), at $g = 1/2$ the Hamiltonian decomposes into $N$ three-site triangles (two per dimer), each of the form
$$h_\triangle(0,1;2) = \frac{1}{2}\mathbf{S}_0 \cdot \mathbf{S}_1 + \frac{1}{2}(\mathbf{S}_0 + \mathbf{S}_1) \cdot \mathbf{S}_2.$$
In `verify_lower_bound_half()`, `run.py` constructs the exact $8 \times 8$ integer matrix $M = 16(h_\triangle + \frac{3}{8}I)$ and verifies $M \succeq 0$ via exact rational $LDL^T$ elimination. Summing over all $N$ triangles gives $H(1/2) \ge -\frac{3}{8} N$, so $e_0(1/2) = -3/8$ and $g_d \ge 1/2$.

## 4. Reproducing

```bash
python3 -I run.py
```

Runs in ~28 seconds using only the Python standard library and outputs:
```json
{"interval": ["1/2", "0.7019074"]}
```

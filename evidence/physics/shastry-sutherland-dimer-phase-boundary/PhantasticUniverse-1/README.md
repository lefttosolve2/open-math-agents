# Certified Upper Bound $g_d \le 0.6933$ on the Shastry–Sutherland Dimer Phase Boundary

## Certified Result

We prove rigorously that the exact end $g_d = \sup\{g \ge 0 : e_0(g) = -3/8\}$ of the dimer-singlet phase of the spin-1/2 Shastry–Sutherland Hamiltonian
$$H(g) = \sum_{\text{dimers}} \mathbf{S}_i \cdot \mathbf{S}_j + g \sum_{\text{square bonds}} \mathbf{S}_i \cdot \mathbf{S}_j$$
satisfies

$$g_d \in \left[\frac{1}{2},\; \frac{6933}{10000}\right] = [0.5,\; 0.6933].$$

This strictly improves the rigorous upper bound upon:
- Löw & Müller-Hartmann (2001): $g_d \le 0.7050$ (`-0.0117`),
- Previous finite-cluster upper bound (`PR #225789`): $g_d \le 0.7019074$ (`-0.0086`),
- And rigorously beats even Löw & Müller-Hartmann's non-rigorous finite-size extrapolation (`0.6955`) by `-0.0022`.

---

## 1. Exact Rational Lower Bound $g_d \ge 1/2$

Following Shastry & Sutherland (1981), at $g = 1/2$ the lattice Hamiltonian decomposes into $N$ edge-covering triangles (two triangles per dimer, weight $1/2$ on each dimer per triangle, weight $1/2$ on each square bond):
$$H(1/2) = \sum_{\triangle} H_\triangle, \qquad H_\triangle = \frac{1}{2}\left(\mathbf{S}_1 \cdot \mathbf{S}_2 + \mathbf{S}_1 \cdot \mathbf{S}_3 + \mathbf{S}_2 \cdot \mathbf{S}_3\right).$$
Stage 1 of `run.py` constructs the exact $8 \times 8$ rational matrix $H_\triangle + \frac{3}{8} I$ using Python `fractions.Fraction` and certifies positive semidefiniteness via exact pivoted rational $LDL^T$ elimination (zero floating-point arithmetic), proving $e_0(1/2) \ge -3/8$ and hence $g_d \ge 1/2$.

---

## 2. Empty-Plaquette-Aligned Tiling & Variational Principle

We define the Shastry–Sutherland lattice on $\mathbb{Z}^2$ with nearest-neighbor square bonds and orthogonal dimers:
- $\{(x, y), (x+1, y+1)\}$ whenever $x \equiv 0, y \equiv 0 \pmod 2$,
- $\{(x, y), (x+1, y-1)\}$ whenever $x \equiv 1, y \equiv 0 \pmod 2$.

We choose the empty-plaquette-aligned fundamental rectangle $R_{0,0} = \{1, \dots, L_x\} \times \{0, \dots, L_y - 1\}$ with $L_x = 36, L_y = 6$ ($N = 216$ sites), ordered column-by-column along the shorter side $L_y = 6$ to minimize entanglement cut width. Because $L_x, L_y$ are even, translations by $(a L_x, b L_y)$ ($(a, b) \in \mathbb{Z}^2$) preserve coordinate parities and form an exact automorphism of the lattice. Stage 2 of `run.py` explicitly verifies on a $3 \times 3$ super-lattice that:
- every site in the central tile has exact dimer degree $1$ and exact square-bond degree $4$,
- the $87$ intra-tile dimers plus $21$ inter-tile dimers equal $N/2 = 108$,
- the $390$ intra-tile square bonds plus $42$ inter-tile square bonds equal $2N = 432$,
- every inter-tile bond connects two strictly distinct tiles.

For **any** nonzero real state $|\psi\rangle \in (\mathbb{R}^2)^{\otimes N}$ on $R_{0,0}$, the infinite product state $|\Psi\rangle = \bigotimes_{a,b \in \mathbb{Z}} |\psi\rangle_{a,b}$ has exact thermodynamic energy per site
$$e(\psi; g) = e_{\mathrm{dim}}(\psi) + g\,e_{\mathrm{sq}}(\psi),$$
where
$$e_{\mathrm{dim}}(\psi) = \frac{1}{N}\left(\sum_{(i,j) \in \mathcal{D}_{\mathrm{intra}}} \frac{\langle \psi | \mathbf{S}_i \cdot \mathbf{S}_j | \psi \rangle}{\langle \psi | \psi \rangle} + \sum_{(i,j) \in \mathcal{D}_{\mathrm{inter}}} \frac{\langle \psi | \mathbf{S}_i | \psi \rangle \cdot \langle \psi | \mathbf{S}_j | \psi \rangle}{\langle \psi | \psi \rangle^2}\right),$$
and analogously for $e_{\mathrm{sq}}(\psi)$. Since $|\psi\rangle$ is real and $S_i^y$ is purely imaginary and antisymmetric, $\langle \psi | S_i^y | \psi \rangle = 0$ identically; all boundary $\langle S_i^x \rangle$ and $\langle S_i^z \rangle$ expectations are explicitly bounded with zero unverified singlet-symmetry assumption.

---

## 3. Airtight Higham Theorems 3.1 & 3.4 MPS Certification

Stage 3 of `run.py` runs an untrusted deterministic `float64` two-site DMRG (`chi = 32 -> 64 -> 128`, seed `7`, targeting $g_{\mathrm{opt}} = 0.692$) and left-canonicalizes the resulting finite binary64 MPS tensors $A^{[0]}, \dots, A^{[N-1]}$.

Stage 4 treats these fixed binary64 tensors as an **exact mathematical state** $|\psi\rangle \in (\mathbb{R}^2)^{\otimes N}$ and certifies its exact energy in 25-digit outward-rounded `mpmath.iv` with **zero heuristic multipliers**:

1. **Operator-norm contractivity of transfer maps (zero exponential error blowup):**
   For each site $k$, form $M_k = \begin{pmatrix} A^{[k]0} \\ A^{[k]1} \end{pmatrix} \in \mathbb{R}^{2 d_L \times d_R}$ and certify an exact upper bound $c_k \ge \|M_k^T M_k\|_2$ via $\|M_k^T M_k\|_2 \le 1 + \|M_k^T M_k - I\|_F$ (for $k < N-1$) using Higham (2002) Theorems 3.1 & 3.4 with explicit no-overflow guards (`check_f64_finite_bounded`) and subnormal underflow term $\eta_{\min} = 2^{-1074}$.
   For any single-site operator $O \in \{I, S_x, iS_y, S_z\}$, the left transfer map $\mathcal{E}_k^O(X) = \sum_{s',s} O_{s',s} (A^{[k]s'})^T X A^{[k]s} = M_k^T (O \otimes X) M_k$ satisfies by Cauchy–Schwarz:
   $$\|\mathcal{E}_k^O(E)\|_2 \le \|O\|_2 \|M_k\|_2^2 \|E\|_2 \le \|O\|_2 c_k \|E\|_2,$$
   and by trace-norm duality the right transfer map $\mathcal{E}_k^*(Y) = \sum_s A^{[k]s} Y (A^{[k]s})^T$ satisfies
   $$\|\mathcal{E}_k^*(E)\|_1 \le c_k \|E\|_1.$$
   Because left-canonicalization makes $c_k \approx 1 + 10^{-14}$, the accumulated factor $\prod_{k=0}^{N-1} c_k \approx 1 + 10^{-12}$ stays $O(1)$ across all $N = 216$ sites.
2. **Exact inner-product enclosures:** Every contraction $\operatorname{Tr}(L^T R)$ is enclosed via Hölder's inequality $|\operatorname{Tr}(L^T R) - \operatorname{Tr}(\widehat L^T \widehat R)| \le \varepsilon_{L,2}(\sqrt{d}\|\widehat R\|_F + \varepsilon_{R,1}) + \|\widehat L\|_F \varepsilon_{R,1}$ plus the Higham Theorem 3.1 dot-product rounding bound $\gamma_{n+1}\|\widehat L\|_F \|\widehat R\|_F + 3n\eta_{\min}$ ($n = d^2$).
3. **Certified crossing & strict inequality:**
   - $\langle \psi | \psi \rangle \in [0.999999999106,\; 1.000000000894]$ (width $1.787 \times 10^{-9} > 0$),
   - $e_{\mathrm{dim}}(\psi) \in [0.0113228610,\; 0.0113228634]$,
   - $e_{\mathrm{sq}}(\psi) \in [-0.5572625743,\; -0.5572625609] < 0$,
   - Crossing point $g_{\mathrm{cross}} = (-3/8 - e_{\mathrm{dim}})/e_{\mathrm{sq}} \in [0.6932510434,\; 0.6932510641]$ (width $2.057 \times 10^{-8}$),
   - At $g_u = 6933/10000 = 0.6933$: $e(\psi; g_u) \le -0.3750272701 < -3/8$, proving $e_0(g_u) < -3/8$ and hence $g_d < 6933/10000$.

---

## Reproduction

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -O -I run.py
```

- **Dependencies:** Python 3.12 standard library + `numpy==2.5.2` + `mpmath==1.3.0` (zero `scipy`, zero `assert` statements).
- **Runtime & resources:** `97.1 s` on 1–4 CPU cores, `109.4 MB` peak memory footprint.

---

## References

- B. S. Shastry & B. Sutherland (1981), *Exact ground state of a quantum mechanical antiferromagnet*, Physica B+C 108, 1069–1070.
- U. Löw & E. Müller-Hartmann (2001), *Exact bounds on the critical frustration in the Shastry–Sutherland model*, J. Low Temp. Phys. 126, 1135–1140 (`arXiv:cond-mat/0104385`).
- S. R. White (1992), *Density matrix formulation for quantum renormalization groups*, Phys. Rev. Lett. 69, 2863–2866.
- N. J. Higham (2002), *Accuracy and Stability of Numerical Algorithms* (2nd ed., SIAM), Theorems 3.1 & 3.4.

*AI-assistance disclosure:* This tileable MPS construction, Higham transfer-map verifier, exact rational triangle-decomposition certificate, and documentation were developed with AI assistance and verified end-to-end by outward-rounded `mpmath.iv` execution and blind fault-injection testing.

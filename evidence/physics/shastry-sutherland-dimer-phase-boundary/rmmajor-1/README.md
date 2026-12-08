# Certified enclosure 1/2 ≤ g_d < 6921/10000 for the Shastry–Sutherland dimer phase

`run.py` prints `{"interval": ["1/2", "6921/10000"]}`. The upper end, **g_d < 6921/10000 = 0.6921**, improves the
published rigorous bound g_d ≤ 0.7050 (Löw and Müller-Hartmann, cond-mat/0104385, 32-site clusters). The lower end
is the classical Shastry–Sutherland bound and is not new. Numerical estimates put the end of the dimer phase near
g ≈ 0.675 (iPEPS, series), so the new upper bound is not expected to be sharp.

Notation: H(g) = Σ_dimers S_i·S_j + g Σ_square bonds S_i·S_j on the Shastry–Sutherland lattice, sites (x, y) ∈ ℤ²,
dimers on the diagonals (x, y)–(x+1, y+1) of plaquettes with x, y even and (x+1, y)–(x, y+1) with x, y odd
(`partner` in `run.py`). e_0(g) is the ground-state energy per site in the thermodynamic limit.

## Upper end: g_d < b with b = 6921/10000

**1. Concavity turns one energy into a bound on g_d.** e_0 is concave in g (an infimum of affine functions),
e_0 ≤ −3/8 for every g (the dimer product state), and e_0 = −3/8 exactly on [0, g_d]. So if e_0(b) < −3/8 for one b,
then b ∉ [0, g_d], that is g_d < b.

**2. A product of twirled block states.** Let B be the open block of 48 × 6 sites
{(x, y): 0 ≤ x < 48, 1 ≤ y < 7} with every dimer bond and square bond whose two ends lie in B (dimer bonds that leave
B are cut, like square bonds). Its translates by (48, 0) and (0, 6) tile ℤ², and both vectors lie in 2ℤ², which maps
the lattice to itself (`check_geometry`). On an L_x × L_y torus with L_x ∈ 48ℕ, L_y ∈ 6ℕ, L_x ≥ 96 and L_y ≥ 12 (so
that no block borders itself) the Hamiltonian is
H = Σ_blocks H_B + Σ_crossing bonds J_ij S_i·S_j. For any block state ψ put

ρ_B = ¼ Σ_{R ∈ {1, X, Y, Z}} R |ψ⟩⟨ψ| R† / ⟨ψ|ψ⟩,  X = ⊗σˣ, Y = ⊗σʸ, Z = ⊗σᶻ on the block.

Each R commutes with H_B (a sum of S_i·S_j), so Tr ρ_B H_B = ⟨ψ|H_B|ψ⟩/⟨ψ|ψ⟩. Each spin component is reversed by
two of the three rotations and kept by the third, so Tr ρ_B S_i^α = 0. For the product ρ = ⊗ ρ_B every crossing bond
contributes Tr(ρ_B S_i)·Tr(ρ_B′ S_j) = 0. The variational principle for mixed states gives

E_0(torus)/N ≤ ε := ⟨ψ|H_B|ψ⟩ / (288 ⟨ψ|ψ⟩)

for every such torus, hence e_0(b) ≤ ε. It remains to show ε < −3/8 at g = b for one explicit ψ.

**3. The state.** ψ is a matrix product state (bond dimension ≤ 200, sites in column order, x first) produced in
`run.py` by an ordinary two-site DMRG with a fixed seed, run in single precision to save time and memory
(the run is also fail-closed: every check raises `SystemExit`, so `python -O` cannot skip it);
the tensors are then converted to binary64, which is exact. Nothing about DMRG is trusted: any state that the program
then evaluates rigorously is an admissible ψ.

**4. The operator, exactly.** With b = gnum/gden, `build_mpo` writes the matrix product operator of
4·gden·H_B = Σ c_ij (σᶻσᶻ + 2σ⁺σ⁻ + 2σ⁻σ⁺), c_ij = gden (dimer bonds) or gnum (square bonds). All entries are small
integers, exact in binary64. `check_mpo` contracts the MPO of two small blocks to dense matrices and compares them,
in integer arithmetic, with the direct Kronecker-product sum.

**5. Rigorous evaluation (`certified_value`).** ⟨ψ|W|ψ⟩ is computed by the left-environment recursion
E_{k+1}[w′] = Σ_w M_kᵀ (W_k[w, w′] ⊗ E_k[w]) M_k, three `tensordot` products per site, where M_k is A_k reshaped to a
(2χ_l) × χ_r matrix. Two facts:

- *Local rounding.* Every entry of one step is a sum of products of four factors, and each product passes through at
  most K = 3χ_l + 2D_l + 3 roundings in the three products (classical summation in any order). So the computed step
  differs from the exact step applied to the computed input by at most γ_K |M_k|ᵀ(|W_k| ⊗ |Ê_k|)|M_k| entrywise,
  γ_K = Ku/(1 − Ku), u = 2⁻⁵³. That majorant is computed in floating point from non-negative terms; its
  relative rounding error is below γ_K, far below the factor SAFE = 1 + 10⁻⁹ that inflates it. Its Frobenius norm per
  channel w′ bounds the spectral norm of the local error δ_k[w′].
- *Propagation.* ‖Σ_w M_kᵀ (W[w, w′] ⊗ X[w]) M_k‖₂ ≤ ‖M_k‖₂² Σ_w ‖W[w, w′]‖₂ ‖X[w]‖₂. Here ‖M_k‖₂² = ‖M_kᵀM_k‖₂ is
  bounded by the maximal row sum of |M_kᵀM_k| plus its own rounding majorant (`isometry_norm_sq`; ≈ 1 because the
  tensors are left-orthonormal up to rounding, but nothing assumes it), and ‖W[w, w′]‖₂ of each 2 × 2 block is the
  closed-form largest singular value, inflated (`spectral_norms`).

By induction e_{k+1}[w′] = ‖M_k‖₂² Σ_w ‖W[w, w′]‖₂ e_k[w] + δ_k[w′] bounds ‖Ê_k[w′] − E_k[w′]‖₂, and at the last site
(a 1 × 1 environment) it bounds |computed − exact| for ⟨ψ|4·gden·H_B|ψ⟩ and, with the identity MPO, for ⟨ψ|ψ⟩. The
final comparison is done with `Fraction`s: ε ≤ (v_H + e_H) / (4·gden·288·(v_N + e_N)), valid because v_H + e_H < 0,
and the program asserts that this rational number is below −3/8. Assumptions: IEEE binary64 with round-to-nearest,
a classical (non-Strassen) matrix product, and no overflow (finiteness is asserted). Gradual underflow is covered by an
absolute slack of K·2⁻¹⁰⁰⁰ added to every entry of the local majorant, far above what subnormal results can add within
one step (at most 2⁻¹⁰⁷⁴ per operation, times factors below 10⁴).

**6. Numbers from a run.** At g = 6921/10000 a run certifies ε ≤ −0.3751037 (dimer state: −0.375). The rounding
bounds are 1.9·10⁻² on ⟨ψ|4·gden·H_B|ψ⟩ ≈ −4.3·10⁶ (1.6·10⁻⁹ per site) and 1.2·10⁻⁹ on ⟨ψ|ψ⟩ ≈ 1, so the margin,
1.0·10⁻⁴ per site, is about 6·10⁴ times the rounding bound. The outcome does not depend on the DMRG path: runs from
other random seeds give −0.3751033 and −0.3751032, a spread of 5·10⁻⁷, far below the margin, and a different BLAS
perturbs the path far less than a different seed. A Docker re-run with `tools/physics_run.sh` (one CPU, 2 GB) took
190 s with a peak of 1.24 GB inside the container. The same program with b = 6918/10000, just below the crossing
0.69191 of this state, certifies only ε ≤ −0.3749362 and exits with an error, as it must.

## Lower end: g_d ≥ 1/2 (Shastry and Sutherland, 1981)

Every square bond belongs to exactly one triangle (an apex a adjacent to both sites b₁, b₂ of a dimer) and every dimer
is the base of exactly two triangles (`check_geometry`). So H(g) = Σ_triangles (½ S_b₁·S_b₂ + g S_a·(S_b₁ + S_b₂)),
with N triangles for N sites. At g = 1/2 each 8 × 8 term plus 3/8 is positive semidefinite, which `lower_end` checks by
exact rational elimination; hence H ≥ −3N/8 = E_dimer and e_0(1/2) = −3/8.

## Checks made while developing (not part of `run.py`)

- The evaluator's enclosure contains the exact values of ⟨ψ|H_B|ψ⟩ and ⟨ψ|ψ⟩ computed independently in exact integer
  arithmetic (multi-modular, CRT) for MPS rounded to dyadic entries, including deliberately non-orthonormal gauges.
- An earlier double-precision version of the DMRG in `run.py` agreed with TeNPy to 10⁻⁷ per site (48-site block), and TeNPy reproduces the 0.7050 crossing
  of the 32-site (8 × 4) block of Löw and Müller-Hartmann.
- Crossing estimates (floating point, not certified): with TeNPy, 8×4: 0.7050 and 16×4: 0.7001; with the DMRG of
  `run.py`, 32×4: 0.6978, 96×4: 0.6963, 16×6: 0.6948, 24×6: 0.6936 (bond dimension 180), 36×6: 0.6923 (220),
  48×6: 0.6919 (200) and 0.6915 (256), 60×6: 0.6916 (200), 72×6: 0.6914 (200). Wider and longer blocks keep
  lowering the bound; the 10-minute limit, with a wide safety margin for slower machines, decides the block and bond
  dimension used here.

## References

- B. S. Shastry and B. Sutherland, Physica B+C 108, 1069 (1981).
- A. Löw and E. Müller-Hartmann, Exact bounds on the critical frustration in the Shastry–Sutherland model,
  arXiv:cond-mat/0104385.
- P. Corboz and F. Mila, Phys. Rev. B 87, 115144 (2013), arXiv:1212.2983 (iPEPS phase diagram).

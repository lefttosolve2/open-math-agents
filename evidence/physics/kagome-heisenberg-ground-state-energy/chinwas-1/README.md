# Kagome Heisenberg e0: an exactly verified three-cluster lower bound

**Claim.** `e0 ∈ [-4492189/10000000, -3/8]`, i.e. e0 ≥ -0.449218900.
The upper end −3/8 is the nearest-neighbour singlet covering value that the problem allows for one-sided claims.
The lower end is above the catalogue's reference −0.454976 (Misguich–Bernu, 24-site cluster).

`python run.py` prints `["-4492189/10000000", "-3/8"]` as its last line. It needs numpy only (plus the standard library) and
uses a single thread: about 278 s with a peak of 1427 MB on our machine (Python 3.12 + numpy 2.2.6, the sandbox versions, run as `python -I run.py` alone in a folder on an otherwise idle machine). run.py sets
`OPENBLAS_NUM_THREADS`, `OMP_NUM_THREADS` and `MKL_NUM_THREADS` to 1 before importing numpy, because the sandbox gives
it one CPU. The certificate data is embedded in run.py as zlib-compressed, base64-encoded JSON. run.py: 329010 bytes,
SHA-256 `fb1612e3302feaad6688841b152fd44839ffc49ac1fdd0f14c1ed234b900ef64`.

## The bound

Write `P_ij = 2 S_i·S_j + 1/2` for the swap of spins i and j. On the periodic L×L patch (3L² sites, 6L² bonds),
`H_L = Σ_b (P_b − 1/2)/2`, so `E_0(L) = (1/2) λ_min(Σ_b P_b) − 3L²/2`.

**Words, orbits and classes.**
- A *word* is a product of disjoint swaps. It is a permutation operator, hence SU(2) invariant.
- For each cluster C_j (a finite set of kagome sites) the certificate gives `M_j = Σ_w a_w w`. This is a rational
  combination of words supported on C_j, with coefficients constant on orbits of the cluster's own symmetry group.
- Two placed words belong to the same *class* κ if an element of the wallpaper group p6m maps one onto the other.
- Let `s_κ = Σ_j Σ_(w on C_j, w ∈ κ) a_w`. The certificate satisfies `s_NN = 1/2` for the class of a single
  nearest-neighbour swap and `s_κ = 0` for every other class.

**Averaging over the torus.** Let G_L be the symmetry group of the torus: L² translations times the 12 point-group
elements. Then

    Σ_j Σ_(g ∈ G_L) g(M_j) = Σ_κ s_κ (12/n_κ) U_κ = Σ_b P_b.

Here U_κ is the sum of all placed words of class κ on the torus and n_κ is their number per unit cell
(n_NN = 6). The identity holds because every placed word of class κ occurs exactly 12L²/(n_κ L²) times among the
images. For L large enough every image g(C_j) embeds injectively and distinct placed words stay distinct, so this
counting is exact. Each g(M_j) is unitarily equivalent to M_j ⊗ 1. Hence

    E_0(L) ≥ (1/2)·12L² Σ_j λ_min(M_j) − 3L²/2,   i.e.   e0 ≥ 2 Σ_j λ_min(M_j) − 1/2,

and the limit L → ∞ keeps the inequality.

## What run.py checks (exact integer arithmetic)

1. **Certificate format.**
   - There is one common denominator D = 240000000.
   - Each cluster comes with its sites, one representative word per orbit with an integer numerator, and an integer
     L_j.
   - The orbits are expanded with the cluster's symmetry group. Every word must be a valid set of disjoint swaps
     inside the cluster, and no orbit may be listed twice.
2. **Class constraints.** The p6m class of every word is computed as a canonical form under the 12 point-group
   elements and lattice translations. The check is exact: `Σ |o|·numer_o = D/2` for the nearest-neighbour class and
   0 for every other class.
3. **`D·M_j − L_j·1 ⪰ 0` on each cluster's whole Hilbert space.**
   - M_j is SU(2) invariant, so its spectrum on the S_z = 0 sector contains its whole spectrum (all three clusters
     have an even number of sites).
   - The sector is split exactly into symmetry blocks: the cluster point group (C1, Z2, D2 or D3, with an integer
     basis for the 2-dimensional D3 irrep) times the global spin flip. run.py checks that the block dimensions add
     up to the sector dimension.
   - Each block is an integer matrix with |entries| < 2^50.
   - **Positive-definiteness proof for each block.**
     - A floating-point Cholesky factor of the Jacobi-scaled block, shifted by 0.8·η·D with η = 1/10000000, is
       rounded to an integer witness L.
     - The residual `2^(2s)·A − L·Lᵀ` is computed exactly. Products of 18-bit integer parts are exact in float64,
       and the final sum is taken modulo 2^64 after proving |R| < 2^62.
     - The residual is shown positive definite by Gershgorin's theorem, with a rigorous bound on the floating-point
       summation.
   - Every failed check raises an exception. The checks use no `assert`, so `python -O` is also safe.
4. **Output.** `A = 2 Σ_j L_j/D − 1/2` is printed as an exact fraction.

## Clusters used

Sites are points (u, v) of the triangular lattice with u, v not both even. The certificate lists the sites of every
cluster; nearest neighbours differ by (±1, 0), (0, ±1) or ±(1, −1).

| cluster | sites | bonds | triangles | symmetry | S_z=0 blocks (× spin flip) | orbits | words | L_j/D |
|---|---|---|---|---|---|---|---|---|
| star3 | 18 | 27 | 9 | D3 (order 6) | 6 (4090, 4090, 4020, 4020, 8100, 8100) | 8657 | 51495 | 0.02514104 |
| hexD2_16_24b | 16 | 24 | 8 | D2 (order 4) | 8 (1568-1667) | 9741 | 38610 | 0.00582227 |
| s16_24b_8t_o2a | 16 | 24 | 8 | Z2 (order 2) | 4 (3200, 3200, 3235, 3235) | 21479 | 42838 | -0.00557275 |

In total there are 39877 orbits and 132943 words. Squared distances are measured as du² + du·dv + dv² in (u, v)
offsets (nearest neighbours at 1). The words were drawn from 1-swap words, 2-swap words, 3-swap words, 4-swap words with every swapped pair at squared distance ≤ 4, 5-swap words with every swapped pair at squared distance ≤ 3; only the classes selected by column generation
appear.

## How the coefficients were found (not needed for checking)

- **Optimisation.** A proximal spectral-bundle method maximises Σ_j λ_min(M_j) over the class-constrained
  coefficients, using symmetry-reduced blocks.
  - In the final runs every lowest eigenvalue used by the optimiser was confirmed by an inertia test (a dense
    Cholesky factorisation of M − (λ − 10⁻⁷)·1). An earlier run without this test followed a spurious eigenvalue;
    the exact verifier exposed it, which is why every snapshot was certified before it was trusted.
  - Word classes beyond 1- and 2-swaps were added in rounds of column generation, scored by the projected gradient of
    the bundle's dual matrix.
- **Rounding.** The coefficients were rounded to the common denominator D. One orbit per class absorbs the rounding
  residual, so the constraints hold exactly. Then L_j = floor((λ_min(rounded M_j) − η)·D).

## Tests

- run.py, copied alone into an empty folder and run with `python -I run.py` under numpy 2.2.6 / Python 3.12 (the
  sandbox versions), prints the interval above.
- The block decomposition was tested against dense spectra (agreement better than 2·10⁻¹²) for D3, D2 and Z2
  clusters.
- The same verifier also checked smaller certificates (rhombus, star3 alone, pairs of clusters).
- Tamper tests on a small certificate: the untouched certificate is accepted. These modified copies are rejected:
  - L_j raised by 2ηD + 10 or by D/1000;
  - one numerator changed by 1, or D doubled (class constraints);
  - a repeated orbit;
  - overlapping swaps;
  - a site index out of range;
  - a moved site.

# Enlarged-subspace upper bound for the pyrochlore Heisenberg antiferromagnet

This certificate bounds the thermodynamic ground-state energy per site of
`H = sum_<ij> S_i . S_j`, with spin one half and nearest-neighbour exchange
`J = 1`, on the three-dimensional pyrochlore lattice. The claimed interval is

```
[-9/16, -0.48651].
```

This is a variational energy enclosure, not an exact solution or a determination
of the magnetic phase. The new contribution concerns the upper endpoint.
Human review of the construction and error analysis remains necessary.

## Attribution and changes

The capacity-two subgraph construction, 48-site tiling, SU(2) basis construction,
and integer/interval verifier are adapted from
[laurilehtinen's PR 237283](https://github.com/lefttosolve2/open-math-agents/pull/237283),
commit `1b488dbce775dd2dd10ca68d7402d5dc96e3ffec`. Its original upper endpoint is
approximately `-0.486373`; its claimed endpoint is `-0.48637`. We independently
replayed that verifier before making changes.

This contribution enlarges the selected 12-spin dimer spaces from
`(90, 145, 65)` to `(125, 240, 137)` in spin sectors `S = 0, 1, 2`.
The resulting coupled 24-spin sector dimensions are `(91994, 202129, 176379)`.
It also increases dyadic operator precision and uses 19-bit centered limbs
instead of 13-bit limbs for exact integer products. The larger limb size
reduces the number of partial matrix products, allowing the enlarged spaces
to remain practical. Runtime assertions retain the exactness and overflow
bounds; the width of the intervals is never reduced without recomputation.
The local-state construction, graph inequalities and physical conventions
are those of the attributed capacity-two method.

The 24-spin ring geometry also appears in
[futurum-dev's PR 219244](https://github.com/lefttosolve2/open-math-agents/pull/219244).
The preceding capacity-one matching construction is documented in
[stalkermustang's PR 222502](https://github.com/lefttosolve2/open-math-agents/pull/222502)
and [thomasharvey94's PR 229353](https://github.com/lefttosolve2/open-math-agents/pull/229353).
The adapted code is used under the repository's Apache-2.0 license.

## Geometry and finite-volume state

The three translation vectors `(4,6,2)`, `(4,0,4)`, `(12,12,0)` have determinant
192 and define a 48-site cell partitioned into two isomorphic 24-spin rings.
`verify_tiling_and_extract_links` verifies integer lattice membership, residue
uniqueness, the 40 internal bonds per ring, and all external contacts. Each
spin has coordination six. Combining double contacts between the same two
rings gives a simple ring graph with twelve distinct neighbours per ring;
there are twelve undirected ring links per cell. The simplicity check matters
for the vacancy inequalities below.

For an open finite box of cells, use a coherent sum over edge subsets `M` with
at most two incident selected links at every ring. A selected edge has a real
rational amplitude `t_e`; its norm weight is `w_e = t_e^2`. Locally there is one
singlet vacuum, sixteen mutually orthonormal triplet tags, and one nine-state
pair space for each of the 120 unordered tag pairs. Each pair space consists
of one spin-zero, one spin-one and one spin-two multiplet. Thus there are 377
multiplets, with their magnetic components understood.

A selected edge places a normalized spin-one singlet on its endpoint tags.
A double-contact edge uses the normalized sum of its two contact channels.
At a degree-two ring, the two tag spins are mapped isometrically into the
corresponding pair space. Distinct edge configurations have orthogonal local
tag records. Consequently the squared norm is exactly

```
Z_G = sum_{M: degree_M <= 2} product_{e in M} w_e.
```

This is an explicit finite-volume wavefunction, not an assumption about the
infinite-system ground state. Its Rayleigh quotient bounds the finite-volume
ground energy from above.

## Local Hilbert spaces and certified operators

The 24-spin ring consists of two 12-spin dimers. Exact non-crossing
valence-bond vectors span highest-weight spaces of spins zero, one and two.
The verifier explicitly checks that the total raising operator annihilates
the selected integer combinations. Floating eigensolvers select useful
vectors, but their eigenvalues are not accepted as certificates. Any
nonsingular selected subspace is admissible; a spectral gap at the cutoff
is not required for validity. For reproducibility, the final cutoffs were
checked to avoid splitting numerically degenerate eigenspaces; their observed
adjacent gaps are approximately 0.0812, 0.00997 and 0.04365.

The integer Gram matrix and an interval Cholesky factor define an exactly
orthonormal basis. Spin addition uses interval Clebsch-Gordan coefficients.
The trial vacuum, single-tag states and pair states are quantized to integer
vectors. Their Gram matrices, ring Hamiltonian and all 64 relevant reduced
spin-transition blocks are then recomputed and enclosed. This verifies the
particular trial state produced on the machine, including the quantization
error, without assuming that numerical optimization found an eigenstate or
an optimum.

The operator representation is `(A, e, r)`: every true entry is enclosed by
`A_ij * 2^e +/- r_ij`. Midpoints are integer dyadics. Matrix multiplication
splits integers into centered base-`2^19` limbs. Each binary64 product and
partial sum is exact because an asserted bound keeps the sum of absolute
integer products below `2^52`. The long inner dimension is processed in
blocks of 4096. Arbitrarily large accumulated products use Python integers;
int64 paths have explicit size guards.

Interval radii account for dyadic rounding, operator truncation and the
orthonormalization transforms. Nonnegative floating radius sums use upward
padding substantially larger than their binary64 rounding bounds. Final
scalar interval operations and Cholesky factors use 30-decimal-digit
`mpmath.iv`. The final endpoint is rounded upwards to a rational decimal.
The exact lower/upper interval comparison is performed separately by the
project checker.

## Energy identity and graph inequalities

For a ring with no selected links, let its energy be `E0`. A selected tag
adds `dE1(k)`. A selected pair adds the excess
`exc(k,l) = dE2(k,l) - dE1(k) - dE1(l)`. Pair energies average the spin-zero,
spin-one and spin-two multiplets with multiplicities 1, 3 and 5.
For an edge `e = (u,v)`, conditioned on zero or one spectator at each endpoint,
the numerator contribution is

```
C_KJ = 2 t_e V_KJ + w_e (D_KJ + dE1(u,e) + dE1(v,e)).
```

Here `V` is the transition between an absent and present edge, and `D` is the
interaction on a present edge. All channels of double-contact links are
included. Rotation parity makes every diagonal one-point spin expectation
zero, so absent links have zero diagonal interaction. Orthogonality of tag
records eliminates other off-diagonal graph configurations.

Write `S1(u) = sum_{e incident u} w_e` and
`S2(u) = sum_{e<f incident u} w_e w_f`. Let

```
q = 1 / (1 + max_u S2(u)),
p = 1 / (1 + max_u S1(u)).
```

On every graph remaining after vertex deletions and capacity reductions,
partition the norm into weights `Z0,Z1,Z2` according to a vertex's degree.
Dropping neighbour restrictions gives `Z1 <= S1 Z0` and `Z2 <= S2 Z0`.
It follows that the probability of degree at most one is at least `q`, and
the conditional probability of degree zero given degree at most one is at
least `p`. The program checks `p <= q` for its chosen amplitudes.

Relative to the partition function with both endpoints of `e` removed,
a single spectator has weight ratio between `w_K q` and `w_K`.
Two spectators have ratio between `w_K w_J q p` and `w_K w_J`:
distinct neighbours give two capacity reductions with lower bound `q^2`,
while a shared neighbour requires both reductions at the same vertex and
gives `q p`. This covers triangles as well as longer cycles.
The combined blocked weight is at most

```
B = S2(u) (1 + S1(v) + S2(v)) + (1 + S1(u)) S2(v),
```

where sums at each endpoint exclude `e`. For a proposed negative edge
bound `M`, the verifier checks the upper endpoint of

```
C_00 - M(1+w_e) - M B
 + sum_{(K,J) != (0,0)} max_{r in [r_lo,r_hi]} (C_KJ-M(1+w_e)) r
```

is nonpositive. This bounds the edge contribution divided by the full norm.
The local pair probability is enclosed by

```
w_k w_l q^2 / (1+S1(u)+S2(u))
 <= P_u(k,l) <=
w_k w_l / (1+q S1(u)).
```

Both endpoints are used when bounding a pair excess of uncertain sign.
Summing two vacuum energies, twelve edge bounds and the pair corrections
per 48-site cell gives the upper endpoint. Open-box boundary terms are
bounded by a constant per missing local interaction and scale as the
surface area. Dividing by the volume and taking the van Hove limit removes
them. No finite periodic-cluster eigenvalue is assumed to equal the
thermodynamic energy.

## Lower endpoint

The lower bound is the unchanged weighted seven-spin hourglass calculation.
Two triangles of three spins share a central spin. With inner-bond weight
one and outer-bond weight one third, angular-momentum addition diagonalizes
the cluster. Exhaustive exact rational evaluation gives minimum `-3/2`.
Placing one hourglass at every lattice site counts each bond twice as an
inner bond and twice as an outer bond. The normalization is therefore
`2(1+1/3)`, giving `-9/16`.
This deliberately modest lower endpoint is not presented as an improvement
of the strongest known lower bound.

## Validation and scope

Run offline with Python 3.12, `numpy==2.2.6`, `mpmath==1.3.0`:

```
python -I run.py
```

The complete Python 3.12.8 / NumPy 2.2.6 / mpmath 1.3.0 replay returned
`{"interval": ["-9/16", "-0.486520302"]}` in 263.98 seconds, with a peak
resident set of 1,531,068,416 bytes on macOS. This lies strictly inside
`claim.json` at the upper endpoint. The submitted program has the same
executable syntax tree as that replay; only attribution and explanatory
comments/docstrings were added. Library-generated floating-point warnings
were present on this macOS installation; all interval checks and assertions
completed, and the independent exact-entry comparisons passed.

Additional independent checks performed during development:

- 4424 exact rational vacancy, spectator and pair inequalities by exhaustive
  subgraph enumeration on triangles, K4, K5 and octahedral graphs, with varied
  weights and vertex capacities.
- Direct expansion of an independent 12-spin, three-ring wavefunction with
  nontrivial SU(2)-equivariant local rotations: norm and decomposed energy
  agreed with direct spin-Hamiltonian evaluation within `4.5e-16`.
- 6480 exact entry comparisons for 19-bit limb products and dyadic enclosures
  against Python arbitrary-precision arithmetic at several integer scales, including inner dimensions 4095, 4096 and 4097.
- 168 coupling coefficients checked using independent symbolic
  Clebsch-Gordan calculations; spectator-traced pair coefficients were also
  derived independently and matched.

These development checks support the implementation; they do not replace the
self-contained verifier or review of the mathematical argument. Local runs
were unsandboxed on macOS. The public `physics-check` job must provide the
Linux offline sandbox check.

Developed with Codex, model reported by the runtime as GPT-6 (the exact
runtime model identifier was not exposed). Numerical exploration also used
SciPy and SymPy outside the submitted verifier. Neither is required to run
`run.py`. No new axiom, exact solution or magnetic-order claim is made.

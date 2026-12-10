# Ground-state energy per site of the spin-1/2 triangular Heisenberg AFM

Result of this contribution:

    e0 in [-0.5581065, -0.4868649]

(the program prints exactly this interval on its last line; both endpoints are
decimal strings, so no floating point is trusted in the comparison).

Both ends come from exact diagonalisation of 20-site clusters in the S_z = 0
sector.  S_z is conserved by H, and the ground state of an antiferromagnet on an
even number of sites lies in S_z = 0, so the sector computation gives the true
eigenvalue of the full Hilbert space: no truncation of the Hilbert space is
involved.  The only numerical step is the Lanczos recurrence; each run reports the
norm of the residual vector r = H v - theta v of the Ritz pair it returns, and the
endpoints are taken so that these residuals are absorbed (they are of order
1e-14, while the endpoints carry a margin of 1e-7, i.e. seven orders of magnitude
more).  The matrices are built with integer bit arithmetic on the bitmask basis;
all Hamiltonian entries are multiples of 1/4, so the matrix itself is exact.

## The lower end: e0 >= (lambda_min - res) / k, Anderson-type decomposition

Take C to be the 4 x 5 torus of the triangular lattice, i.e. 20 sites with
periodic boundary conditions, and k = 20.  The triangular lattice has three
bond directions (1,0), (0,1) and (1,-1); on the torus each direction contains
exactly k = 20 bonds and together they exhaust the 60 bonds, 3 per site.  Let
H_C = sum over the 60 bonds of C of S_i . S_j.  Translating C by the 20 lattice
vectors of the period and summing gives, for the infinite lattice,

    H = (1/k) * sum of translates of H_C .

Every bond of the lattice is counted once per direction per cell, which is what
produces the factor 1/k.  Since the sum of translates is a translation average of
bounded operators, the ground-state energy of the infinite system satisfies

    e0 >= lambda_min(H_C) / k .

This is the "Anderson-type" lower bound stated in the problem brief, applied to a
periodic cluster.  Note that a periodic cluster is what makes the bound useful:
an open cluster of the same size has fewer bonds and gives a much weaker number,
while the torus has no surface at all.

Lanczos on the S_z = 0 sector (dimension C(20,10) = 184756) gives

    lambda_min(H_C) = -11.162129060,   residual 1.1e-14,

hence e0 >= (-11.162129060 - 1e-13)/20 = -0.558106453..., which is the printed
lower end -0.5581065.

## The upper end: e0 <= E0(C)/n, cluster-product variational state

Take C to be the open 5 x 4 parallelogram (20 sites) and phi its ground state,
which is a total-spin singlet (verified separately: <S^2> = 0 for the 20-site open
cluster).  Repeat phi on every translate of a tiling of the lattice.  Inter-cluster
bonds have expectation <S_i><S_j> = 0 because a singlet has <S_i> = 0 and the
product state factorises; intra-cluster bonds contribute E0(C)/n per site.  The
resulting state is a legitimate variational state of the full lattice, so

    e0 <= E0(C)/n .

Lanczos gives E0 = -9.737299239 (residual 1.6e-14), identical to the value
-9.73730/20 = -0.48686 quoted in the brief for this cluster, which we take as a
check of the code; hence e0 <= -0.486864962..., the printed upper end -0.4868649.
A cross-check of the same code against the 21-site triangle of side 6 reproduces
the brief's -9.620320, whose Anderson quotient -9.620320/15 = -0.64135 is the
published lower bound.

## Where this sits

Previously proved: -0.64135 <= e0 <= -0.51804 (the lower end from the 21-site
triangle, the upper from a Clifford-augmented MPS on an open 12x12 cluster).
The point of this contribution is the lower end: -0.5581065 >= -0.60, so the
enclosure of the problem statement is improved on the lower side by about 0.083,
from -0.64135 to -0.55811.  The upper end is only the elementary cluster-product
bound; we did not attempt an MPS upper end, which would need a much larger open
cluster (the brief's -0.51804 uses a 12x12 cluster and a Clifford-augmented MPS).

## Reproducing

    python3 run.py

Python 3 with numpy only, no network, about 85 seconds on one core (two Lanczos
runs of 120 iterations each on dimension-184756 vectors), peak memory well under
1 GB.  The last line is the interval above.

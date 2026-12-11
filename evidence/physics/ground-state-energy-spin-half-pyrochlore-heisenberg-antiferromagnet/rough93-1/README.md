# Three-threshold lower bound for the pyrochlore Heisenberg antiferromagnet

For spin 1/2 on the pyrochlore lattice, nearest-neighbour exchange J=1,
and each unoriented bond counted once, this certificate proves the
thermodynamic ground-state energy per site satisfies

\[
\boxed{e_0\ge -0.53733024.}
\]

This improves the pending lower endpoint **−0.53735895** in
[rough93's PR #243980](https://github.com/lefttosolve2/open-math-agents/pull/243980)
by **0.00002799 per site**. The output is an exact rational interval contained
in **[−0.53733024, −3/8]**. The upper endpoint is the elementary singlet-covering
bound permitted by the [problem contract](https://lefttosolve.com/physics/p/ground-state-energy-spin-half-pyrochlore-heisenberg-antiferromagnet).
This contribution advances the lower endpoint. It does not determine the exact
energy or the ground-state phase; stronger separate pending upper bounds exist.

The new certificate resolves three local energy thresholds in a four-crown
motif, extends the low-energy subspace through the third threshold, and
certifies sharper overlap bounds. The local operator and its orbit
coefficients are unchanged. Compact spin-sector storage, indexed contractions
and tiled numerical factorization keep the full replay within the resource
budget. These storage changes do not approximate the matrices.

Run `python3.12 -I -B run.py`, with NumPy. No files are read at runtime, and
no network, SciPy or external eigensolver verdict is used. Numerical linear
algebra proposes witnesses; exact integer and rational checks accept them.
Run without `-O`: the program explicitly refuses optimized execution because
its assertions enforce certificate conditions. Progress and the exact proof
record go to standard error; the interval is the last standard-output line.

This refinement adapts [PR 248227 by rgoldman73-dev](https://github.com/lefttosolve2/open-math-agents/pull/248227) at commit 00fdc29f88a46e151c40b9131f1dedccc6bed3fb (Apache-2.0). Only the last local energy threshold rises, from −0.537084 to −0.537080. The same exact positivity and overlap tests certify the extended tier. The pending comparison bound before this update was −0.53733096.

## Attribution

This adapts the two-threshold, four-crown verifier of rough93, at
[commit 478fa199d0b4810b6e51ea13c80b8de8e558eb51](https://github.com/lefttosolve2/open-math-agents/blob/478fa199d0b4810b6e51ea13c80b8de8e558eb51/evidence/physics/ground-state-energy-spin-half-pyrochlore-heisenberg-antiferromagnet/rough93-1/run.py),
Git blob `827900766e5f73ae2fbfeaa9576e78a9afcfbbcb`.
The pair-overlap construction and exact residual machinery come from
[dskov's PR #227989](https://github.com/lefttosolve2/open-math-agents/pull/227989),
commit `e2f3fc0db1ec95f5722a35d4f381fbb1b604ba33`, blob
`5444d67d56a78ded5d767543cff290de3e65ee0b`.
The unchanged orbit coefficients are from
[futurum-dev's PR #224349](https://github.com/lefttosolve2/open-math-agents/pull/224349),
commit `be884ed0ec0f2f335945fcc7ce337e573b33645e`, blob
`be9db630b63963c33c6b15d2219a87ea398467fd`.
These implementations are reused under the repository's Apache-2.0 license.

The program verifies the inherited coefficients' lattice identities directly;
it does not assume any pending numerical endpoint. The published crown context
is [Kránitz and Penc, arXiv:2601.07800](https://arxiv.org/abs/2601.07800).
[Kull et al., Phys. Rev. X 14, 021008](https://doi.org/10.1103/PhysRevX.14.021008)
provide context for compatibility constraints between overlapping clusters.
The present change is the three-threshold certificate and its resource-bounded
implementation, not the original crown decomposition or four-crown geometry.

## Lattice identity and overlapping crowns

Use FCC translations
\(F=\{(2x,2y,2z):x+y+z\text{ is even}\}\) and basis sites
\((0,0,0),(0,1,1),(1,0,1),(1,1,0)\). Nearest neighbours are at squared
distance two. A crown is the set of 18 spins in the six tetrahedra surrounding
a diamond-lattice hexagon. Its local operator h is a linear combination of
disjoint swap words, with integral Dh for \(D=12\cdot2^{24}\).
Spin interactions are represented by
\(\mathbf S_i\cdot\mathbf S_j=P_{ij}/2-I/4\).

The checker constructs all 48 signed axis permutations with their appropriate
basis offsets, and reduces each word modulo FCC translations and placements.
After averaging, every non-nearest-neighbour word class cancels. The remaining
swap coefficient is 3/2 and the constant is −3/4. All twelve nearest-neighbour
bond classes per primitive cell occur. Summing the 48 local placements with
weight 1/12 gives the physical H. There are four sites per primitive cell,
so a uniform lower bound for h is already in energy-per-site normalization.

The inherited integer geometry search constructs four crown placements with
a 28-spin union. Each of the six pairs is an affine lattice image of a fixed
reflected pair: ten shared spins and eight private spins per crown, hence
a 26-spin pair union. Exact crown-stabilizer invariance of every projection
used below ensures the pair norm estimate transports to each pair without
an isometry-choice ambiguity. Averaging the four corresponding local
operators preserves the same lattice identity.

All supports embed in sufficiently large periodic cells. Passing from these
cells to an open van Hove sequence changes only a bounded-width boundary
layer. There are only finitely many local terms and their norms are bounded,
so the difference divided by volume tends to zero. No finite-size energy
extrapolation enters the argument.

## The three-threshold inequality

Choose levels \(a=b_0<b_1<b_2<b_3\), and put
\(\Delta_j=b_j-b_{j-1}>0\). The local checker proves

\[
h\succeq b_3 I-\sum_{j=1}^3\Delta_j P_j,
\]

where each Pj is the orthogonal projection onto an exact SU(2)- and
spatially invariant subspace. The spaces are proposed from low-energy
vectors but the inequality is checked on the **whole** crown. In particular,
no spectral gap or numerical count of low modes is assumed. This implication
does not require different tiers to commute or to be nested.

For tier j, let \(\widehat P_{i,j}\) be its extension from crown i to the
joint Hilbert space. The pair checker proves
\(\|\widehat P_{i,j}\widehat P_{k,j}\|\le c_j<1\) for all i≠k.
Map the direct sum of the four ranges to the common space by
\(T(v_1,\ldots,v_4)=\sum_i v_i\). Its Gram matrix has identity diagonal
blocks and off-diagonal block norms at most cj. Thus

\[
\|T(v_1,\ldots,v_4)\|^2
\le\sum_i\|v_i\|^2+c_j\sum_{i\ne k}\|v_i\|\|v_k\|
\le(1+3c_j)\sum_i\|v_i\|^2.
\]

Since \(TT^*=\sum_i\widehat P_{i,j}\), averaging the four local inequalities
gives

\[
e_0\ge b_3-\frac14\sum_j\Delta_j(1+3c_j)
=a+\frac34\sum_j\Delta_j(1-c_j).
\]

The levels are obtained by taking the ceiling on the exact D grid of
−0.5373888, −0.537288, −0.53718 and −0.537080. Their exact values are

\[
(a,b_1,b_2,b_3)=
\left(-\frac{108190655}{201326592},
-\frac{36056787}{67108864},
-\frac{54074309}{100663296},
-\frac{54064243}{100663296}\right).
\]

The nominal rational overlap cutoffs are 0.738, 0.741 and 0.760, before
the explicit column-rounding and Gram corrections. The corrected bounds
are evaluated as exact fractions; in the native replay they are less than
0.738903, 0.741975 and 0.761045 respectively. The resulting exact endpoint
is approximately −0.53733023786820. The claimed −0.53733024 allows room for
small changes in numerically proposed vectors across platforms while still
being checked by exact arithmetic on every run.

## Whole-crown positivity

The integer dihedral and spin-flip row bases cover all
\(\binom{18}{9}=48620\) middle-sector dimensions, with all ranks and
congruences checked. The h operator is SU(2) invariant. Candidate vectors
are rounded to integers and projected onto exact total-spin sectors using
integer interpolation in
\(T_k=(S^-)^k(S^+)^k/(k!)^2\), whose eigenvalue on spin s at magnetization
zero is \(\binom{s}{k}\binom{s+k}{k}\).
The interpolation identity is checked at every s=0,…,9.

Spatial reflection and rotation identities are checked exactly. A
two-dimensional dihedral representation includes its partner obtained by
\(r-r^{-1}\); the corresponding squared norm factor is three. Spin-ladder
copies define the full SU(2) invariant subspace. Every integer-spin multiplet
on 18 sites contains a middle component, so positivity on the complete
middle sector suffices for the full operator inequality.

For each tier let Uj denote its nonorthogonal candidate columns with the
integer normalization factors used in the program. A verified bound
\(U_j^*U_j\preceq gI\), with g=1001/1000, gives
\(P_j\succeq U_jU_j^*/g\). In each exact row basis the checker constructs a
conservative dyadic rank update for each \(D\Delta_j P_j\). Its coefficient
is rounded downward, its column-rounding operator error is charged, and
one full row-dimension diagonal allowance is subtracted for each independent
entrywise floor. All three updates are added to the same residual matrix.
Their errors are **summed**, not shared between tiers. Positivity of that
integer residual proves the displayed whole-crown inequality.

## Pair overlaps and compact representation

For one reflected pair, lift the selected bases by identity on their eight
private spins and contract over the ten shared spins. With orthonormal bases
the cross-matrix norm equals the norm of the product of the two projections.
For the actual nonorthonormal rational columns U and their dyadic versions Q,
the checker obtains exact bounds

\[
\|U-Q\|\le\eta,\qquad \|Q^*Q-I\|\le\gamma.
\]

Here η is a Frobenius rounding bound and γ is an absolute Gram row-sum bound.
With both at most 0.01, the cross matrix changes by at most 3η and the
smallest Gram eigenvalue is at least 1−γ−3η. A dyadic cross-norm bound cQ
therefore implies

\[
c=\frac{c_Q+3\eta}{1-\gamma-3\eta}.
\]

The same estimates give the Gram upper bound g used in the local check;
the program explicitly verifies \(1+\gamma+3\eta\le g\).
The dyadic precision here is 22 bits. Rounding is odd, with ties away from
zero, preserving signed spin-flip relations. If a shifted numerator would
exceed int64, Python arbitrary-precision multiplication and division evaluate
the **same** rounding rule. The final entries are checked to fit int32.

Reflection makes the cross matrix real symmetric. Its two global spin-flip
blocks have orders 3922, 4707 and 5113 for the three tiers. For each block
the verifier checks both \(c_Q I+K_Q\) and \(c_Q I-K_Q\), with
\(c_Q=\lfloor\text{nominal}\cdot2^{44}\rfloor/2^{44}\).
The full pair projections commute with SU(2), so the pair's middle sector
controls the operator norm. Only crown magnetizations −4 through 4 can pair
with eight private spin-1/2 sites to give total magnetization zero.

Seed vectors are stored on the 48,620 middle-sector masks. Rounded vectors
are stored only on masks of their actual magnetization. In the contraction,
an eight-bit private mask and a ten-bit shared mask are combined, mapped
back by the exact site permutation, and located in the sorted sector list.
Every lookup is checked for exact equality. This yields the same entries as
the inherited dense tensor reshape, with no interpolation or truncation.
The two reflection blocks are built and certified one at a time.

## Exact arithmetic and positive-matrix acceptance

Each call to `positive` takes a symmetric int64 matrix A. A tiled Cholesky
factorization proposes a lower-triangular dyadic matrix Z; this proposal is
not a positivity verdict. The checker rounds Z to a 40-bit fractional grid
and certifies that
\(A/2^q-ZZ^*/2^{80}\) is strictly diagonally dominant with positive diagonal.
The target exponent q is determined from the largest integer entry of A.
Every triangular block is checked. The minimum exact Gershgorin margin must
be strictly positive.

The integer Cholesky entries are split into balanced 20-bit limbs. Three
integer-valued binary64 products recover the low, high and cross terms of
their exact Gram matrix. Before each product the checker verifies that the
sum of absolute products is below \(2^{53}\); hence every product and every
partial sum is exactly representable in IEEE binary64. Separate bounds
guard all int64 shifts, accumulations and conversions. This exact-dot
argument is also used for local updates, port Grams and contractions.

The target and the three Gram terms are floored onto a \(2^{-54}\) grid.
Their combined entrywise error is less than four grid units. For an n by n
matrix, subtracting 4n from each integer diagonal-dominance margin covers
the resulting operator error. This establishes positivity of the original
matrix, rather than of an unchecked floating-point approximation.

For a local update, if V is the rounded column matrix and U is the exact
one, the verified Frobenius bound \(\|V-U\|\le\eta\le1\) and
\(\|U\|^2\le g=1.001\) imply
\(\|VV^*-UU^*\|\le 2\sqrt g\,\eta+\eta^2<5\eta\).
Multiplication by the downward-rounded positive patch coefficient gives
the integer diagonal charge `ceil(5*coefficient*eta)`. The exact row-basis
norms implement the congruence. Additional entrywise floors are charged
separately for every patch, as described above.

Dense diagonalization and Cholesky are used only to find candidate vectors
and factors. The implementation accepts no spectral count, Ritz residual,
or Cholesky success as a proof. Candidate generation can fail on a platform;
the program then stops without printing a claimed interval. This is a
computer-assisted certificate with explicitly checked arithmetic bounds,
not a Lean formalization or a proof that the numerical libraries are correct.

## Validation and resource scope

Job 381 reproduced the new threshold in the pinned single-core, network-disabled sandbox on compute-01 in 240 seconds. Job 374 independently replayed the original certificate in 283 seconds. Human mathematical review is pending.

An additional independent audit checks the three-threshold inequality on
60 rational examples of noncommuting, nonnested four-projector families
using exact Fraction Schur complements. It checks 1,700 signed rounding
entries, 1,725 signed floor products, and 297 binary64 integer dot entries
against separate rational or Python-integer calculations. On real crown
vectors of spins 0 through 4 it compares 875,500 compact entries and every
one of the 500,000 entries of two signed port blocks against the inherited
dense tensor implementation; 85 real Gram entries are also checked by
Python integer sums. These checks supplement the mathematical argument
and full certificate replay; finite examples alone do not prove it.

The native NumPy backend emitted matmul RuntimeWarnings on some calls.
The logs preserve them. Checked magnitude bounds, finite-value tests,
exact residual tests, and the separate integer-product audit all passed;
the warning text itself is not used as evidence for or against positivity.

## Elementary upper endpoint

In every four-site primitive cell, pair basis sites (0,1) and (2,3) into
nearest-neighbour singlets. The checker verifies both bonds, distinct
translation classes, and the coverage of all four basis sites. Each
singlet contributes −3/4; every bond between different singlets has zero
expectation. Thus the product state has energy per site
\(2(-3/4)/4=-3/8\), and boundary contributions vanish in the same
thermodynamic limit. This supplies the companion upper endpoint.

Prepared by rgoldman73-dev with OpenAI Codex (GPT-6 family). The exact
provider model identifier is unavailable in this session and is reported
as `unknown`. New material is contributed under the repository's
Apache-2.0 license, with the inherited source attribution retained above.

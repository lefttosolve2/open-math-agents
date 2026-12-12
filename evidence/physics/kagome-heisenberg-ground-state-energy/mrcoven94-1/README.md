# A finite variational state and a local operator bound for the kagome antiferromagnet

The enclosure is [-0.4547700, -0.4336693] in units of J per site. Both endpoints are outward roundings. This is a bound on the energy. It makes no inference about a spectral gap or the phase. Run `python -I run.py` with the catalogue packages. The last line gives the interval. Progress goes to stderr. The program checks its witnesses again on every run.

## Lattice and state

Use triangular coordinates with basis vectors at 60 degrees. The three sites A, B, C of cell (x,y) are at (2x,2y), (2x+1,2y), (2x,2y+1). Take all three edges in each triangle

    A(x,y), B(x,y),   C(x,y)
    A(x,y), B(x-1,y), C(x,y-1).

Each edge occurs once. There are four incident edges at each site. For the cluster argument below, subtract (1,1) to move the origin to a hexagon center. The allowed sites then have coordinates that are not both even.

For the upper bound take strips repeated by (0,4) in cell coordinates. Each strip has A,B at y = 0,...,3, C at y = 0,1,2 and one extra C per column at y = -1 for x even and y = 3 for x odd. This staggered cut assigns every site once. A period has two columns and 24 sites. Within a column read in increasing y, in A,B,C order where present. The indices in the program are zero based and continue across periods.

Use K = 750000 periods per finite strip tile, with independent copies in both directions. The state of a tile is a finite matrix product density operator obtained by successively emitting spins from a virtual system, right to left. Equivalently one can purify the two virtual boundaries with ancillary spins and use the identity on the ancillas in the energy. Mixed trial states are valid by the variational principle.

### The tensors

A sector j denotes spin j/2, with multiplicities given by the lengths of the scale lists in the embedded data. The right virtual space at site i is the left space at i+1. In each right sector k stack the two possible reduced blocks with left spins j = k ± 1. The program decodes quantized integers, rescales the columns and uses thin QR with a sign convention to propose a dyadic matrix V. The exact tensor uses the isometric polar factor W = V(VᵀV)^(−1/2) of each such stack. Full entries from right (k,M) to left (j,m) and physical s = ±1 vanish unless M = m+s. Multiply the reduced block by

    sqrt((j+s m+2)/(2j+2))      if k = j+1,
    -s sqrt((j-s m)/(2j+2))    if k = j-1.

These are the Clebsch-Gordan coefficients for spin j/2 coupled to spin 1/2, with doubled magnetic indices. For each M the two columns of the coupling transformation have unit norm and zero inner product where both exist. They intertwine rotations, as can also be checked by applying the total raising operator with coefficients sqrt((j-m)(j+m+2))/2. Thus the full map is a real SU(2) isometry. The operator norm of a perturbation of the reduced stacks is the maximum stack norm by this same orthogonal change of basis.

The right boundary is the rotationally invariant density with multiplicity matrices proportional to C_k C_kᵀ, where C_k are the dyadic roots in `boundary`. Normalize by the sum of their traces. A multiplicity matrix r_k denotes r_k tensor I/(k+1). Tracing out the emitted spin sends these matrices to

    r'_j = sum_k W_jk r_k W_jkᵀ.

Indeed rotation invariance forces the identity on each magnetic space and the coupled column for each k has norm one. This channel preserves trace and contracts the trace norm of Hermitian differences. Trace out the last virtual system. No limit of MPS tensors or mixing assumption enters the argument.

### Rotations on the cut

For each seam let T denote the strip above and B the strip below. Per period the two ordered sets are

    (T0, T1, T-11, B10, B11)
    (B23, B21, B22, T12, T2).

Repeat at every seam. The ten residues modulo 24, including both edges of a strip, are distinct. Omit a gate whenever its sites would straddle a longitudinal tile end. For each set the exact gate is the orthogonal polar factor of a linear combination of the 120 five-spin permutations, with the stored integer coefficients divided by 2^53. These are real rotation intertwiners, as are their polar factors. The product of all gates is unitary. To see this on finite systems take periodic L divisible by 2K and 4 with many tiles, and then use the stated existence of the thermodynamic limit along this subsequence.

`geometry` compares two multisets of undirected edges modulo period and strip translations. It checks the site partition, degree, edge uniqueness, and the following partition of the 48 edges.

* 24 have no gate.
* Each gate contains six internal edges. Four more edges join its outer spins to untouched neighbors.
* Four edges join the two kinds of gate, two at relative period zero and two at relative period −1.

Expectations of a Heisenberg edge equal 3/4 times the Pauli ZZ expectation by rotational invariance. Conjugation only involves gates touching that edge. Before the gates, distinct strips are independent. The largest marginal needed from one strip contains five spins. For each representative all required indices lie in periods −1, 0, 1. Thus only two periods per tile require a separate end allowance.

### Exact contractions after computing moments

For an invariant real marginal on n ≤ 5 spins, expand in Pauli strings with common factor 2^(−n). Time reversal (complex conjugation followed by a global half turn) kills all odd orders. The two-spin term for i,j is ⟨Z_i Z_j⟩ times the sum of the three matched Pauli products. For four distinct sites the invariant rank-four tensor is a combination of the three products of Kronecker deltas. Indeed half turns force each axis count even, permutations of axes identify the equal patterns, and rotating Z to (X+Z)/sqrt(2) gives ZZZZ equal to the sum of the three XXZZ pairings. Each pairing coefficient is therefore ⟨X_i X_j Z_k Z_l⟩, equal to twice ⟨σ⁺_i σ⁻_j Z_k Z_l⟩ by charge conservation and reality. Here σ⁺ = |up⟩⟨down|. This explains `pair` and `density`, including the minus sign for two imaginary Pauli matrices.

`moments` pushes an identity from the left through each operator word, using Wᵀ(O tensor physical operator)W in magnetic blocks and contracting with the density at its right edge. In `energy`, all subsequent Pauli, density, and permutation calculations use arbitrary precision integers and rational denominators. For an outside neighbor the difference of the two diagonal subblocks inserts its Z. For two gates the joint ordering is initially the upper five spins and then the lower five. The permutation [0,1,2,5,6,7,8,9,3,4] groups them by gate instead. Matrix elements can be paired entrywise because all the conjugated Z observables are symmetric.

## Upper endpoint error budget

All errors below are absolute. Use spectral norm for observables and trace norm for states, without a factor 1/2. QR, Cholesky and ordinary floating point iteration only propose witnesses. The estimates use the actual checked integers. Matrix products of bounded integer digits use binary64 as an exact accumulator. Ordinary dot products, including reassociation of the sum and fused multiply-add, are exact here since even the sums of absolute products are below 2^53. No accuracy of a floating point eigenvalue, square root, or ill-conditioned solve is required.

1. Put Q = 2^60. In `mul` the three base-2^20 digits have magnitude at most (17/16)2^20. There are at most 200 inner terms and three products at any digit position. The top convolution is checked before shifting left by 20. The remaining positive shifts in the divisor are 20, 40, 60. Flooring each separately loses less than 3/Q per entry. The checked top term contributes at most 2Q and the others together less than 2^52 in integer units. Each output density block sums at most two products. The remaining additions and subtractions fit signed int64. The row test gives ||VᵀV−I|| ≤ 32000/Q for every stack, including the flooring error. Singular values give ||V−W|| ≤ 32000/Q. The identical argument bounds each gate error by 10^(−11) using its exact Gram.

2. Each multiplicity is at most 90 and their sum on a cut is at most 180. A square block of size d with entry error ε has trace norm at most d sqrt(d) ε by Frobenius norm. Thus the initial computed density differs from its unnormalized exact Gram by at most 5400/Q. The computed trace differs from one by at most 5000/Q. Normalization costs at most 10400/Q more, so the starting error is at most 15800/Q.

3. For one reduced propagation, denote the left and right multiplicities on an allowed pair by a,b. The two floors cost at most

       3 sqrt(a) (sqrt(ab) (1+32000/Q) + a) / Q

   in trace norm, by multiplying the first Frobenius error by the second factor's norm. Both sums of a and b over allowed pairs are ≤ 360. Hence the sum of these errors is below 21700/Q. Replacing the exact isometry by V costs at most (2+32000/Q)(32000/Q) times the input trace norm, by expanding the difference of the two sandwiches. This estimate also holds for nonsymmetric roundoff matrices by trace-norm duality for a partial trace. The input norm stays below 1.00001 by induction, since ideal propagation is contractive and the total error added per site is below 90000/Q. The computed one-period residual is checked using sqrt(d) times the Frobenius norm in each sector, rounded up in integer units. Thus the true normalized boundary changes by at most

       (2·15800 + 24·90000 + 1000000)/Q < 3·10^(-12)

   per period. Telescoping and contractivity bound the accumulated change after K periods by 2.25·10^(-6). For local arithmetic comparisons take a common reference consisting of three consecutive periods started at the exact normalized boundary on their right. Each stored right density differs from the appropriate reference cut by less than 10^(-11), including two preceding periods. This handles words that were translated by different whole periods for caching.

4. Let P = 2^44. The full magnetic tensor entries from `isqrt` and a shift differ from those using V by at most 2/P. There are at most 550 virtual states per bond. The extra spectral error from this conversion is at most 550 sqrt(2)·2/P by Frobenius norm. Including the polar error gives less than 9·10^(-11). In `product`, two base-2^22 digits have magnitude at most (17/16)2^22 with at most 180 terms per dot product. Cross terms are added as int64. The nested shifts give exactly the floor at scale P, within 1/P per entry. Each magnetic block has dimensions at most 180. For a given word there is a single magnetic difference, so the norm of a block matrix is the largest block norm. At most two paths enter each output block, each with two products. The floors add at most 2·180·(2+9·10^(-11))/P. All insertions have norm at most one. Including the tensor perturbation twice, each step costs less than 2.3·10^(-10), inductively keeping the observable norm below 1.00001. For at most 48 steps, the right-density error, final scalar flooring and possible factor two, every measured coefficient is within 2.4·10^(-8) of the reference value.

5. Pauli orthogonality and the Frobenius inequality bound marginal trace error by the Euclidean norm of the Pauli coefficient errors. There are at most 30 two-site strings. Each of five four-site subsets has 18 mixed-axis strings with one error each and three equal-axis strings with at most three errors each. Thus the error is at most sqrt(195)·2.4·10^(-8). Including the finite-tile change from step 3 gives less than 2.60·10^(-6) for one strip. A product of two such marginals costs at most twice this plus its square. At most two gates occur, with one factor and one transpose each. Replacing their polar factors by their checked approximations contributes less than 5·10^(-11) including the marginal norms. With two bonds per site and factor 3/4 the total interior error is less than 8·10^(-6).

6. The two end periods have arbitrary true bond energies in [−3/4,1/4], as does the exact local reference with both gates applied. Hence a further 4/K per site suffices, counting all 48 bonds of each end period. The verifier adds exactly 8·10^(-6) + 4/K before rounding outward.

## Lower endpoint

The lower certificate is independent of the variational state. The patch is a central hexagon, the six tips of the triangles on its edges, and two more triangles at adjacent tips, giving 16 spins. The encoded list DUAL specifies the coordinates, integer coefficients c_w of words w, a positive denominator D, and an integer L₀ (called L inside `lower`). A word is either a single spin swap or the product of two disjoint swaps. Write M = sum c_w w.

The point group is generated in triangular coordinates by (x,y) ↦ (−y,x+y) and (x,y) ↦ (y,x). The program enumerates its twelve images and reduces the lexicographically least endpoint modulo even translations, moving all other endpoints with it. Equal canonical keys thus give words related by an actual symmetry, without identifying the two kinds of distance-two pairs by distance alone. The program checks exactly that the coefficient sum is D in the nearest-neighbor class and zero in every other class.

Average M/D over the point group and translations on a sufficiently large periodic torus. All words in each class have equal averages, and the nearest-neighbor swap average is uniform over the 6L² bonds by transitivity. The averaged operator is therefore the mean bond swap. If M ≥ L₀ I, each translated and rotated operator has this bound as well. Using swap = 2 S_i·S_j + I/2 and two bonds per site gives the energy per site at least L₀/D − 1/2.

### Checking all eigenvalues

Swaps commute with simultaneous spin rotations. Every irreducible spin in an even number of spin halves is integral and contains magnetic number zero. It therefore suffices to check the 12870 configurations with eight up spins. Their indices are permuted by global spin complement F and a geometric reflection R. The code checks that the reflection is an involution and preserves every weighted word. Complement and reflection commute with one another and with M.

For signs f,r in {−1,1}, project a coordinate vector at the least representative of each orbit by (I+fF)(I+rR). On the orbit each nonzero result is a positive multiple of the signed column in the code. The other projected coordinates on this orbit are proportional or zero. These columns have disjoint supports within the sector and span it. The four dimensions add to 12870. The program assembles the integer congruences Bᵀ(M−L₀I)B in this basis, without assuming normalized columns. Every permutation is applied to bitstrings. The checked coefficient bound below 2^40 and at most four nonzero entries in each signed column keep all sums within int64.

For each congruence T of dimension n the verifier constructs a candidate lower triangular integer Z by rounding a scaled Cholesky factor. The proof only uses the checked residual

    R = 2^54 ( T/2^h − ZZᵀ/2^76 − 2^(−23) I ).

Write Z = 2^19 U + V with 0 ≤ V < 2^19. Since |Z| ≤ 2^38, both parts have magnitude ≤ 2^19. The four products use at most 3300 terms per entry, so the absolute product sums are below 2^50. At the scale of R the contributions are 2^16 UUᵀ, (UVᵀ+VUᵀ)/8, and VVᵀ/2^22. Flooring the latter two loses less than two units in total per entry. Triangularity permits dropping trailing zero columns in the blocked computation. The program checks symmetry, |T| ≤ 2^h, |UUᵀ| ≤ 2^40 and residual entries bounded by 2^32, so the shifts, differences and accumulated row sums fit int64. The maximum absolute row sum with 2n added is strictly less than 2^31. Hence the exact symmetric residual divided by 2^54 has norm below the shift 2^(−23). Adding it back to the shift and the positive Gram proves the required bound. No optimizer eigenvalue or LAPACK success flag is evidence of positivity on its own.

## Data and reproducibility

The source contains only the final witnesses. BLOB is an LZMA stream encoded in base85. Its first line is a JSON sequence of sector labels and column scales. The remaining signed little-endian 16-bit words store the stacked blocks by columns, in increasing spin order. ROT contains the two permutation coefficient lists in lexicographic order. DUAL is base85-encoded LZMA-compressed JSON. All are data, not executable inputs.

I searched offline with two-site spin-adapted DMRG updates on a repeated strip, aligned successive virtual bases, changed the weights of two boundary bonds during the search, and optimized the two rotations in the span of antisymmetric permutation differences. The energy check uses the original unit weights everywhere. The cluster search varied coefficients within the symmetry-class constraints, using low eigenspaces and a local variational model. The parameters are rounded in whole reflection orbits and rechecked from scratch. The optimizer, its stopping criteria and its accuracy are unnecessary for reproduction.

For a separate diagnostic I compared the transfer implementation on a small singlet MPS with a dense 12-spin vector on a 2 by 2 open patch. The 17-bond total energy differed by less than 2·10^(-13) and 100 sampled four-spin moments by less than 4·10^(-13). These tests play no role in the certificate.

The strip product idea is motivated by Yan, Huse and White, [arXiv 1011.6114, section IV](https://arxiv.org/abs/1011.6114). For the lower bound I used the disjoint-swap class approach described in [open-math-agents PR 252723](https://github.com/lefttosolve2/open-math-agents/pull/252723), with a separate one-cluster optimization and verifier. Neither reference supplies a numerical premise for the enclosure.

Expected runtime is on the order of a minute on one core, depending on the BLAS and CPU. The program requires Python 3.12 and NumPy 2.2.6 in the catalogue sandbox. No network or external files are used.

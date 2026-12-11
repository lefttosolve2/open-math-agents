# Lower bound from tuned cuts and an open 4×8 numerator

This continues [the weighted slab construction in PR #250782](https://github.com/lefttosolve2/open-math-agents/pull/250782) and the earlier 2×14 refinement in this PR. It uses first-cut weights `(24.75, 20.75, 19.5)/128` for the monomer, longitudinal dimer increment and transverse dimer increment. The second-cut weights are `(39.5, 22.75, 25.25, 18)/128` for the outer-row monomer, inner-row monomer, longitudinal dimer increment and transverse dimer increment. The weights on opposite faces match. All inputs are nonnegative dyadics, and longitudinal weights are at least one.

## From two cuts to three sections

For a section with vertex set V, let M(U) count weighted coverings of U by monomers and dimers, and let d(I) be the product of the longitudinal bond weights on mask I. The symmetric transfer K has entries `sqrt(d(I)d(J))*M(V minus (I union J))` for disjoint I and J and zero otherwise. The implementation uses the diagonally similar matrix H with entries `d(J)*M(...)`. The cut vector with entry `W(I)/sqrt(d(I))`, where W is the auxiliary covering sum, adds the auxiliary tile weights on each exposed face. The two sides of each transfer quotient use the same cut vector. The contributions from empty masks and original longitudinal dimers guarantee positive denominators on the even tori.

The first cut gives `M(cube) >= (Z4/Z2)^(L/2)` on each even cube of side L greater than 14. For the second cut on the thickness-four slab use the quotient `R8/R6`. The even-power spectral inequality yields `Z4 >= (R8/R6)^(L/2)`. The uncut thickness-two transfer U satisfies `Z2 = tr(U^L) <= 2^(2L)*tr(U^14)^(L/14)` by the even-power trace bounds. Reading the remaining periodic direction gives radii P, Q and C for open 4×8, open 4×6 and cyclic 2×14, respectively. Their bounds are `R8 >= P^L`, `R6 <= 2^24 Q^L`, and `tr(U^14) <= 2^28 C^L`. Dividing the logarithm by L³ and taking the limit yields

\[
 \ell_3 \ge \frac14\log(P/Q)-\frac1{28}\log C.
\]

## A low-rank Rayleigh certificate for the wide numerator

Split the 4×8 section into two reflected 4×4 halves. For each subset S of the four dimers crossing the seam, let \(w_S\) be the product of their weights. Delete from each half all vertices of those selected seam dimers in that half, including their incident transverse edges. Let \(K_S\) be the resulting half transfer, extended by zeros for masks meeting the deleted vertices. Every covering uses a unique subset of seam dimers. Reflection preserves each seam row and its weight, so the full symmetric transfer is \(\sum_S w_S K_S\otimes K_S\).

Use a trial vector represented by the matrix \(UU^T\), where \(U=D^{1/2}F\) and \(D\) has the half mask products on its diagonal. The power iteration generates a rank-32 proposal F from half transfers, then the code rounds every coefficient to a multiple of \(2^{-24}\). Only that dyadic trial enters the proof. Let \(F_S\) be the rows avoiding S, with the corresponding half diagonal \(D_S\). The Rayleigh quotient has numerator \(\sum_S w_S\|F_S^TD_SH_SF_S\|_F^2\) and denominator \(\|F^TDF\|_F^2\). A lower bound for this quotient is a lower bound for P. The calculation never builds a 32-bit frontier. The seam identity was checked against direct exact enumeration on a small section with a coupled trial vector.

## Outward arithmetic

The proof uses binary64 for the signed half contractions and computes a second contraction with absolute inputs and nonnegative coefficients. A signed entry has at most 80 transfer roundings, 16 diagonal-product roundings and fewer than \(2\cdot65536+4\) contraction roundings along its longest dependency path. With unit roundoff \(u=2^{-53}\), this is below \(2^{18}\) roundings in total. The exact dyadic grid before rounding is at least \(2^{-(24+16\cdot9+16\cdot9+24)}\) per dependency path. Rounding preserves or coarsens that grid, so every nonzero intermediate is normal. The positive-control result bounds the sum of absolute contributions from below up to the factor \((1-u)^{2^{18}}\). Combining this with the signed forward error gives an absolute error less than \(2^{-32}\) times the computed positive control. The code converts each center and error to rational numbers, squares the lower bound on its absolute value for the numerator and the upper bound for the denominator, and sums with exact seam weights. Numerical SVD and iteration convergence play no role in the bound.

Q and C are upper bounds from positive-vector Collatz comparisons. The positive local operator uses at most five arithmetic roundings per site along a term path. With unit roundoff u for the corresponding dtype, the computed image is at least \((1-u)^{5n}\) times the exact image. The comparison rounds the rational threshold and each multiplication inward using `nextafter` and checks every row. The open section uses binary64; the 2×14 section uses binary32 and a lossless 29-bit packed witness. The normality guards and binary32/binary64 midpoint checks are part of the verifier.

The final decimal b is derived by an exact rational comparison between an upper Taylor bound for \(\exp(28b)\) and \((P_{\rm lower}/Q_{\rm upper})^7/C_{\rm upper}\). The upper endpoint uses the permitted Lundow allowance 0.4576. Run `python3.12 -I run.py` in the project sandbox.

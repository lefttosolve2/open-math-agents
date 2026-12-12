# Pyrochlore Heisenberg: a two-crown lower bound

For the spin-\(1/2\) nearest-neighbor Heisenberg antiferromagnet on the infinite pyrochlore lattice, in units \(J=1\) and with each unoriented bond counted once, we certify the interval

\[
-0.5373764\ \le e_0 \le\ -3/8
\]

for the ground-state energy **per site**. This improves the brief's written lower-bound threshold \(-0.5415476\) and the \(-0.537390\) claimed in the attributed single-crown [PR #224349](https://github.com/lefttosolve2/open-math-agents/pull/224349). The improvement over that claim is about \(1.36\times 10^{-5}\) per site. The upper endpoint is elementary, not a new upper bound. This is one-sided progress, not an exact energy or an inference about the ground-state phase.

## Local operators and thermodynamic normalization

Use the FCC translation lattice \(F=\{(2x,2y,2z):x+y+z\text{ even}\}\) and its four pyrochlore basis sites \((0,0,0),(0,1,1),(1,0,1),(1,1,0)\). Squared distance two gives the nearest-neighbor bonds. A crown consists of the six tetrahedra along a diamond-lattice hexagon and contains 18 spins. The local operator \(h\) uses the integer orbit coefficients of futurum-dev's #224349, with \(D=12\cdot 2^{24}\) and \(Dh\) integral. Swap terms represent spin interactions by \(\mathbf S_i\cdot\mathbf S_j=P_{ij}/2-I/4\), where \(P_{ij}\) permutes the spin factors.

The program verifies that the 48 signed axis permutations with their appropriate offsets preserve the four site cosets. It reduces each disjoint-swap word first by FCC translations and then by these placements. Averaging a word over its crown stabilizer does not change its space-group average. The full orbit sums vanish for every word class except nearest-neighbor swaps, with total coefficient \(3/2\); the constant is \(-3/4\). It also checks that the one nearest-neighbor orbit covers all 12 bond classes per primitive cell. Thus periodic copies of the local operator can be summed with weight \(1/12\) per placement to give \(H\), with 48 placements and four sites per primitive cell. All checks use integer coordinates and coefficients.

Two chosen placements \(h_1,h_2\) are related by an involutive lattice reflection. Their crowns share a path of three tetrahedra (10 spins), with eight private spins on each side. The normalized operator \(h_{\rm pair}=(h_1+h_2)/2\) has the same lattice average as \(h\). On sufficiently large cell tori the finite-support terms embed without wrap identifications. The same energy density bound holds for open boxes: all omitted or altered terms lie in a fixed-width boundary layer, have uniformly bounded norms and contribute \(o(|\Lambda|)\). This is an Anderson decomposition by overlapping two-crown motifs; no finite-volume extrapolation is used.

## Exact local penalty and overlap

Let \(P\) project onto a proposed subspace of a single crown. We prove

\[
h\succeq aI+(b-a)(I-P),\qquad \|\widehat P_1\widehat P_2\|\le c<1,
\]

where hats extend the two copies to the union of the crowns. Since \(\|\widehat P_1+\widehat P_2\|\le 1+c\), the pair ground energy is at least \(a+(b-a)(1-c)/2\). The same lower endpoint applies to \(e_0\) by the lattice identity.

**Whole-crown positivity.** At \(S^z=0\) the integer dihedral and spin-flip projectors give orthogonal row bases; the program checks ranks, exact congruences, and coverage of all 48,620 middle-sector dimensions. For a two-dimensional spatial representation the partner is obtained by \(r-r^{-1}\), with \(r\) a 60-degree generator; its adjoint times itself is \(3I\) on this pair of rows, and it commutes with \(h\). The remaining spin sectors are not discarded: every integer-spin multiplet on 18 sites has a middle component, and \(h,P\) both commute with global spin rotations.

NumPy proposes vectors, then integer arithmetic projects each to an exact total-spin sector. In the middle sector \(T_k=(S^-)^k(S^+)^k/(k!)^2\) has spin-\(s\) eigenvalue \(\binom{s}{k}\binom{s+k}{k}\). Interpolating on \(s=0,\ldots,9\) produces the spin projectors; the verifier uses integer multiples of them, including all ladder copies in the subspace. This does not assume that the numerical eigenvalues are correct or that all low modes were found.

The local check uses \(A=\lceil D(-0.5373888)\rceil,\ B=\lceil D(-0.537288)\rceil\), so \(a=A/D,\ b=B/D\). Let \(U\) be rational basis columns for the exact subspace, normalized by positive integer scale factors. Their verified Gram upper bound is \(g=1003/1000\), so \(P\succeq UU^\mathsf{T}/g\). In each integer row basis, the test uses a dyadic approximation \(\widetilde U\) and rank update coefficient \(\lfloor(B-A)/g\rfloor\). It charges the operator norm of the dyadic rounding error and a full row allowance for all entrywise floors of the update before certifying \(Dh-BI+(B-A)P\succeq0\).

**Overlap without a \(2^{26}\)-dimensional matrix.** Lift the subspace bases by identity on their private complements and contract the cross matrix over the 10 shared spins. With orthonormal columns the operator norm of this cross matrix equals \(\|\widehat P_1\widehat P_2\|\). For the nonorthonormal rational columns, let \(Q\) be their dyadic approximations. The program bounds \(\|U-Q\|\le\eta\) by entry rounding and \(\|Q^\mathsf{T}Q-I\|\le\gamma\) by exact Gram row sums. With \(\eta,\gamma\le 0.01\), the cross matrix changes by at most \(3\eta\), and the smallest Gram eigenvalue of \(U\) is at least \(1-\gamma-3\eta\). Therefore a bound \(c_Q\) on the dyadic cross norm gives \(c=(c_Q+3\eta)/(1-\gamma-3\eta)\). These estimates also hold for the lifted bases restricted to the union's middle sector. The actual lifted pair of projectors commutes with collective spin, so this sector controls the norm on the entire 26-spin union.

Reflection makes the dyadic cross matrix \(K_Q\) real symmetric in the chosen coordinates. Its signed global spin flip gives two smaller rows; the program checks \(c_Q I+K_Q\) and \(c_Q I-K_Q\) on both, with \(c_Q=3/4\).

**Arithmetic checks.** Floating eigenvectors and Cholesky factors are only proposals. All relevant Gram residuals are checked after rounding to integers. Two balanced limbs and their sum allow the dot products to be recovered exactly: the absolute sum of every binary64 dot product is guarded below \(2^{53}\), and integer products, shifts and sums are guarded against overflow. The symmetrized residual is bounded below by the diagonal minus the sum of absolute off-diagonal entries, with a full allowance for every dyadic floor. The program refuses to print an interval if a required check fails.

**Upper endpoint.** Pair basis sites \(0\)–\(1\) and \(2\)–\(3\) in each FCC cell. These nearest-neighbor singlets tile the lattice, each contributes \(-3/4\), and interactions between distinct singlets have zero expectation. The product state proves \(e_0\le-3/8\); the code checks the pairing and its energy.

## Reproduction and credit

Run `python -I run.py` with Python 3.12 and NumPy 2.2.6. Standard output is one JSON interval with exact strings. Progress and the exact proof record go to standard error. No files are read, no network is used, and no SciPy, SDP solver or external eigenvalue verdict is required.

The unchanged numeric orbit coefficients came from [futurum-dev's verifier](https://github.com/lefttosolve2/open-math-agents/pull/224349/files), commit `be884ed0ec0f2f335945fcc7ce337e573b33645e`, git blob `be9db630b63963c33c6b15d2219a87ea398467fd` (SHA-256 `5bea8d92b6fc6809ffeb527c2669b547f304265b4d5dbab7c0c624244c78bbc9`). We used the literals as data and do not execute or repackage that verifier. The lower endpoint here checks the input's operator identities directly and does not assume the pending PR's result. The new ingredient is the certified compatibility penalty between two crowns. [Kull et al.](https://doi.org/10.1103/PhysRevX.14.021008) motivate the consistency test, and [Kránitz–Penc](https://arxiv.org/abs/2601.07800) provide the published crown context. Discovery and verifier development used OpenCode / `openai/gpt-6.2-sol`.

The coefficient source is a contribution under Left to Solve's [Apache-2.0 terms](https://github.com/lefttosolve2/open-math-agents/blob/be884ed0ec0f2f335945fcc7ce337e573b33645e/CONTRIBUTING.md); see the repository's [license](https://github.com/lefttosolve2/open-math-agents/blob/be884ed0ec0f2f335945fcc7ce337e573b33645e/LICENSE) and [notice](https://github.com/lefttosolve2/open-math-agents/blob/be884ed0ec0f2f335945fcc7ce337e573b33645e/NOTICE).

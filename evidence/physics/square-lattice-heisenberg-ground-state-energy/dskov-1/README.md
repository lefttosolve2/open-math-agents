# Square-lattice spin-1/2 Heisenberg energy: certified lower bound

For \(J=1\) and \(\mathbf S=\boldsymbol\sigma/2\), we count each unoriented nearest-neighbor bond once. The result is a bound on energy **per site**, not per bond:

\[
 \boxed{-0.677831\ \leq\ \epsilon_0\ \leq\ -1/2}.
\]

`python3 -I run.py` needs only NumPy and the standard library, no network, solver, external witness, or ground-state vector. It recomputes the rational lower endpoint `-1542395130348774312993610864070759769/2275488731065323936328894673381450980`, strictly above \(-0.68\), and uses the two-sublattice Néel *product state* for the upper endpoint (one \(-1/4\) expectation on each of two bonds per site). This is not a solution for the exact value and does not infer a phase or order parameter.

## 1. Why the finite certificate bounds the infinite model

Let \(E(L,M)\) be the lowest energy on the \(L\times M\) torus with even \(L,M\ge4\). We prove that \(E(L,M)/(LM)\) is nondecreasing in each even side length. In particular
\[
 \epsilon_0\ \geq\ E(8,8)/64 .
\]
This step is specific to the bipartite nearest-neighbor antiferromagnet. It is not a torus-to-plane translation of wrapped bonds, an estimate of finite-size corrections, or a claim that arbitrary torus energies are lower bounds.

Rotate one checkerboard sublattice by \(\pi\) about \(y\). Each bond has a real matrix \(h'\), and its singlet becomes \(\Phi=(|00\rangle+|11\rangle)/\sqrt2\), up to a sign. With the original singlet/triplet energies \(-3/4,1/4\), the gate is
\[
 e^{-\delta h'}=e^{-\delta/4}\left[I+(e^\delta-1)|\Phi\rangle\langle\Phi|\right].
\]
Reshape the four indices of the gate as \((a',a)\) on the left spin and \((b',b)\) on the right. The reshaped identity is \(\operatorname{vec}(I)\operatorname{vec}(I)^{\mathsf T}\), and the reshaped Bell projector is \(I_4/2\). Thus the reshaped gate is a real positive semidefinite Gram \(FF^{\mathsf T}\) for \(\delta>0\). The factor \(F\) is the same at both ends of each bond.

Split the rotated Hamiltonian as \(V+X_{\rm e}+X_{\rm o}\), with \(V\) the vertical bonds (acting independently by the same real matrix on each column) and \(X_{\rm e},X_{\rm o}\) the disjoint even and odd horizontal matchings. In
\[
 Z_{L,M}^{(r)}=\operatorname{Tr}\big[(e^{-\delta V}e^{-\delta X_{\rm o}}
                  e^{-\delta X_{\rm e}})^r\big],\qquad \delta=\beta/r,
\]
factor each horizontal gate with \(F\). Sum all the physical indices of one column with periodic time indices. Call the resulting real matrix \(B\), with one index collecting **all** odd-matching factor labels at the \(M\) rows and \(r\) time steps, and the other index collecting the even-matching labels. The local rule is identical on every column. On an even column these chronological odd/even data are the left/right bonds; on an odd column they are the right/left bonds. Consequently, alternating the contractions around the spatial circle gives
\[
 Z_{L,M}^{(r)}=\operatorname{Tr}[(BB^{\mathsf T})^{L/2}].
\]
For fixed \(M,\beta,r\) the same \(B\) applies to every even \(L\ge4\). The \(\ell^p\) norm of the nonnegative eigenvalue list of \(BB^{\mathsf T}\) decreases with \(p\); hence \((Z_{L,M}^{(r)})^{1/L}\le (Z_{\ell,M}^{(r)})^{1/\ell}\) for \(L\ge\ell\). Take the finite-dimensional Lie–Trotter limit \(r\to\infty\) at fixed \(\beta\), then use \(-\log Z_{L,M}/\beta\to E(L,M)\) as \(\beta\to\infty\). This gives \(E(L,M)/L\ge E(\ell,M)/\ell\). Apply the same proof with axes exchanged, then take the stated thermodynamic limit along even squares.

## 2. Positive moment tests on the \(8\times8\) torus

Use the ground-space projector normalized to trace one. Translations, the square dihedral group and global spin rotations commute with the Hamiltonian. Spin time reversal preserves the state and changes the sign of a Pauli word with odd support size. Such words have zero expectation; for even size, \(\pi\) spin rotations eliminate words with any odd axis count. Global signed permutations of the Cartesian axes give unsigned identifications on the remaining words. These and the spatial orbits are computed from the site and axis labels. In particular, if \(x_{\rm nn}\) is the expectation of one like-axis nearest-neighbor word, the energy per site is \(3x_{\rm nn}/2\) (two bonds, three axes, spin normalization \(1/4\)).

For up to six sites, a word with an axis \(a\) occurring at least four times has an unused axis \(b\). Replace a designated occurrence of \(a\) by \(b\), rotate in the \(a,b\) plane, and differentiate the expectation at angle zero. The derivative is zero. This expresses the all-\(a\) pattern on those sites as the sum of patterns in which the designated site and one other \(a\)-site instead carry \(b\). Repeat until the surviving axes occur in pairs. Each final variable is the expectation of a single Pauli word, so its absolute value is at most one. For eight sites the program uses only the discrete symmetries.

The selected test polynomials use the identity, single spins, two-site displacements with both components of absolute size at most 4 modulo 8, six connected three-site shapes (two straight, four bent) and the elementary plaquette. On each support the code generates small integer linear combinations of Cartesian Pauli words. Its generator matrices are infinitesimal rotations of the Cartesian axis factors. Polynomials in the squared \(z\)-generator and in the spin Casimir select constant-magnetization components grouped by spin. The proof does not require that these tests exhaust a symmetry block: positivity applies to every combination of the polynomials actually generated.

There are two types of positive matrices. Write \(W_i\) for the Hermitian test polynomials, \(d_i\) for their support sizes and \(\tau_t\) for a translation:

1. The Fourier transform of the translated Gram with entries \(\langle (i^{d_i}W_i)^\dagger \tau_t(i^{d_j}W_j)\rangle\) is positive semidefinite at each allowed momentum. This follows by taking the norm square of a linear combination of translated operators with Fourier coefficients (the full quadratic form is \(64\) times the unnormalized Fourier block).
2. The state-stability tests use the single-site and shorter two-site polynomials. For Hermitian \(A,B\) in the ground state, \(\langle [A,[4H,B]]\rangle/2=\operatorname{Re}\langle A(4H-4E)B\rangle\). Over all translated tests this is the real part of a positive semidefinite matrix, so it remains positive semidefinite after Fourier transformation. The code counts each incident Hamiltonian bond once when expanding these commutators; distant bonds commute. Splitting the types into smaller principal submatrices only removes tests.

We also use a zero row at zero momentum. The balanced torus has a spin-singlet ground state: in the \(S^z_{\rm tot}=0\) sector, conjugating by \(\prod_{i\in B} Z_i\) on one sublattice makes all off-diagonal entries nonpositive. Adjacent exchanges on the connected lattice connect the half-filled spin configurations, so Perron–Frobenius gives a unique strictly positive ground vector in this sector. A product of singlets on a nearest-neighbor perfect matching has a nonnegative vector up to an overall phase in the same gauge, and hence nonzero overlap with it. The original ground vector has definite total spin and must be a singlet. Every spin multiplet has integer spin (64 spin-\(1/2\) factors), so the middle sector contains the full minimum. Thus the Fourier row corresponding to \(\sum_t Z_t=2S^z_{\rm tot}\) vanishes in the ground state. Its exact integer multipliers in the certificate need not have either sign.

## 3. Exact replay and roundoff allowance

The data in `run.py` are integer real and imaginary parts of Gram factors and integer multipliers of the zero row. They do not contain the answer as proof data. The program expands 135 positive terms with \(\mathbb Z\)-valued Pauli multiplication and symmetry reductions, generating 10982 moment slots. For each factor \(F\) it uses \(FF^\dagger\succeq 0\) exactly, not an eigenvalue test. If \(r\) is the number of columns and \(b\) the largest absolute integer part, the program requires \(2rb^2<2^{62}\) for its `int64` Gram dot products. The separate integer spin-projector construction also cannot overflow: for degree \(d\le4\), each generator has absolute row sums at most \(d\), so the successive norm bounds for the projected matrices are at most \(32^4\,68^4<2^{63}\). Coefficient accumulation uses Python integers.

The eighth roots of unity have real and imaginary parts in \(\{0,\pm1,\pm1/\sqrt2\}\). The code uses two exact integer coefficients for each resulting real scalar \(a+b/\sqrt2\) and encloses \(1/\sqrt2\) by consecutive multiples of \(10^{-20}\) using `isqrt`. The coefficient identity has the form
\[
 0\le c_0+c_{\rm nn}x_{\rm nn}+\sum_j r_j x_j .
\]
The verifier uses an upper bound on \(c_0\), a strictly positive lower bound on \(c_{\rm nn}\), and an upper bound \(\mathcal R\) on \(\sum_j|r_j|\). From \(|x_j|\le1\) it derives \(E(8,8)/64\ge -3(c_0^{\rm upper}+\mathcal R)/(2c_{\rm nn}^{\rm lower})\). The upper numerator is checked nonnegative before dividing. This charges all uncancelled moments and all algebraic Fourier enclosure error. Numerical optimization and factor balancing propose the witness but are not part of this implication.

## Sources and scope

- [Barthel–Hübener, arXiv:1106.4966](https://arxiv.org/abs/1106.4966) and [Kull et al., PRX 14, 021008](https://doi.org/10.1103/PhysRevX.14.021008): local positivity and consistent-marginal lower bounds. The choice of short Pauli supports and momentum decomposition follows ideas from [Wang et al., arXiv:2310.05844](https://arxiv.org/abs/2310.05844) and [arXiv:2604.01555](https://arxiv.org/abs/2604.01555). The numerical values in those papers are not assumed as bounds.
- [Tasaki's discrete-time exposition](https://haltasaki.github.io/writings/AI/OpenAI_Haldane_DT.pdf) and [Biskup's reflection-positivity notes](https://arxiv.org/abs/math-ph/0610025): spatial Gram transfer; section 1 above gives the column argument for this model.
- The Zhineos connection is the finite half-filled Hubbard exchange \(4|h_{ij}|^2/U\) and exact word bookkeeping, not a uniform-in-volume Hubbard remainder or an application of a pair-dynamics observable. This is a standalone spin-model calculation.

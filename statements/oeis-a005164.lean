import Mathlib

/-!
# A005164: Number of alternating sign 2n+1 X 2n+1 matrices invariant under all symmetries of the square.

Source: https://oeis.org/A005164
Credit: @crapimge

The OEIS entry (offset 0, terms 1, 1, 1, 2, 4, 13, 46, 248, 1516, 13654, ...) has one comment
about its values:

  Hagendorf and Lienardy give a (conjectured) formula in terms of multiple contour integrals.
  - Jean Lienardy, Aug 15 2020

The reference behind that comment is C. Hagendorf and J. Lienardy, The open XXZ chain at
Delta = -1/2 and the boundary quantum Knizhnik-Zamolodchikov equations, arXiv:2008.03220
(J. Stat. Mech. (2021) 013104), Section 5. In that paper an alternating sign matrix is a square
integer matrix with entries in {-1, 0, 1}, every row and column sum equal to 1, and non-zero
entries alternating in sign along every row and column (Section 5, before Figure 3); a TSASM is
an alternating sign matrix invariant under all symmetries of the square, which the paper writes
as the relations a_ij = a_ji = a_{i(M+1-j)} for all i, j (eq. (5.4) there), and these relations
have no solution for even M, so the size is M = 2m+1.

What the source conjectures, verbatim (Section 5, Conjecture 5.5 / eq. (5.6)):

  S_N(x, tau) = (1 + x(x - tau))^(n/2) * A_TS(2N+1; t, tau),  t = (1+x)/(1+x(x-tau))^(1/2),

where S_N(x, tau) is a sum of components of the ground-state vector of the spin chain and
A_TS(2m+1; t, tau) = sum over TSASMs A of size 2m+1 of t^(mu(A)) tau^(nu(A)), with mu(A) the
number of non-zero entries on the diagonal and nu(A) the number of non-zero entries above the
diagonal of the triangular part of the upper-left m x m block (eqs. (5.2)-(5.5) there). The paper
notes that the TSASM numbers are A_TS(2m+1) = A_TS(2m+1; 1, 1) = S_m(0, 1), and that they are
obtainable from the multiple contour integral (eq. (5.7))

  S_N(x,tau) = oint...oint prod_{k=1..n} du_k/(2 pi i) (u_k+x)(1+tau u_k+u_k^2)^(N-2n) /
      [ u_k^(N-n+k) (1 - prod_{j<=k} u_j) ] * prod_{1<=i<=j<=N} (1 - u_i u_j)
      * prod_{1<=i<j<=n} (u_j-u_k)(tau+u_i+u_j)(1+tau u_j+u_i u_j)

(which the paper calls the first such formula in the literature), and that the conjecture also
implies the curious equality (eq. (5.8))

  A_TS(2N+3; 1, tau) = A_TS(2N+1; 1+tau, tau).

Conventions fixed in this file.
* Alternating sign matrix: entries in {-1, 0, 1}, every row and every column sums to 1, and every
  initial partial sum of every row and every column is 0 or 1. This is the standard equivalent of
  the paper's non-zero entries alternating in sign, and it is the definition already used for the
  neighbouring OEIS entries A005158 and A005160 in this repository.
* All symmetries of the square: the transpose a_ij = a_ji together with the horizontal flip
  a_ij = a_{i, M+1-j}. These two generate the full group of 8 symmetries, and they are exactly
  the two relations that the paper (and Robbins, Symmetry classes of alternating sign matrices,
  arXiv:math/0008045, class 8) writes down. With rows and columns indexed 0, ..., M-1,
  Fin.rev j = M-1-j is the flip. Both relations are imposed; a matrix invariant under them is
  invariant under the whole group, hence under the 90 degree rotation in particular.
* Order: the sequence is indexed by m with size 2m+1 (OEIS offset 0, so m = 0 gives the 1 x 1
  matrix), and m = 0, ..., 9 reproduces the OEIS data 1, 1, 1, 2, 4, 13, 46, 248, 1516, 13654.
  There is no TSASM of even size, so only odd sizes are counted and no degenerate case is
  excluded or added. Indices of the triangular part are 0, ..., m-1 in this file where the paper
  writes 1, ..., m; mu and nu count non-zero entries there.
* mu and nu are taken with absolute values, as in the source, so they are non-negative and the
  weights are integer powers.

What theorem main states. It states eq. (5.8) of the source: the refined TSASM generating
functions satisfy A_TS(2N+3; 1, tau) = A_TS(2N+1; 1+tau, tau) for all N >= 0, as an identity of
integer polynomials in tau. This is the one consequence of Conjecture 5.5 that is written in the
source and that concerns the TSASM numbers of A005164 alone. The contour-integral statement
itself, eq. (5.7), is NOT encoded here: it is an iterated contour integral of a rational function
around a contour prescribed only as curves around certain simple poles, and it is a statement
about the spin-chain quantities S_N, not a closed formula for the numbers. See the accompanying
report for that decision.

The case tau = 1 of main reads A005164(n+1) = sum over TSASMs A of size 2n+1 of 2^(mu(A)).
-/

namespace OMA.S_oeis_a005164

/-- A is an M x M alternating sign matrix: entries in {-1, 0, 1}, every row and column sums to
1, and every initial partial sum of every row and of every column is 0 or 1. -/
def IsASM {M : ℕ} (A : Matrix (Fin M) (Fin M) ℤ) : Prop :=
  (∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1) ∧
  (∀ i, ∑ j : Fin M, A i j = 1) ∧
  (∀ j, ∑ i : Fin M, A i j = 1) ∧
  (∀ i k : Fin M,
    let s := ∑ j ∈ Finset.univ.filter (· ≤ k), A i j
    s = 0 ∨ s = 1) ∧
  (∀ j k : Fin M,
    let s := ∑ i ∈ Finset.univ.filter (· ≤ k), A i j
    s = 0 ∨ s = 1)

/-- A TSASM: an alternating sign matrix invariant under all symmetries of the square, that is
a_ij = a_ji and a_ij = a_{i, M-1-j} for all i, j. -/
def IsTSASM {M : ℕ} (A : Matrix (Fin M) (Fin M) ℤ) : Prop :=
  IsASM A ∧ (∀ i j, A j i = A i j) ∧ (∀ i j, A i (Fin.rev j) = A i j)

/-- A005164(m): the number of alternating sign (2m+1) x (2m+1) matrices invariant under all
symmetries of the square. -/
noncomputable def a (m : ℕ) : ℕ :=
  Set.ncard {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ | IsTSASM A}

/-- mu(A): the number of non-zero entries on the diagonal of the triangular part of the
upper-left m x m block of a TSASM A of size 2m+1. -/
noncomputable def mu {m : ℕ} (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ) : ℕ :=
  ∑ i : Fin m, (A ⟨i, by omega⟩ ⟨i, by omega⟩).natAbs

/-- nu(A): the number of non-zero entries above the diagonal of the triangular part of the
upper-left m x m block of a TSASM A of size 2m+1. -/
noncomputable def nu {m : ℕ} (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ) : ℕ :=
  ∑ i : Fin m, ∑ j : Fin m,
    if (i : ℕ) < (j : ℕ) then (A ⟨i, by omega⟩ ⟨j, by omega⟩).natAbs else 0

/-- The integer matrix attached to a matrix with entries in Fin 3, sent to -1, 0, 1 by
0 |-> -1, 1 |-> 0, 2 |-> 1. Every integer matrix with entries in {-1, 0, 1} arises this way. -/
def toMat {M : ℕ} (A : Matrix (Fin M) (Fin M) (Fin 3)) : Matrix (Fin M) (Fin M) ℤ :=
  A.map (fun b => ((b : ℕ) : ℤ) - 1)

/-- A_TS(2m+1; t, tau), the weighted enumeration of TSASMs of size 2m+1 by the number of
non-zero entries on and above the diagonal of their triangular part. -/
noncomputable def ats (m : ℕ) (t τ : ℤ) : ℤ := by
  classical
  exact ∑ A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) (Fin 3),
    if IsTSASM (toMat A) then t ^ mu (toMat A) * τ ^ nu (toMat A) else 0

/-- Eq. (5.8) of Hagendorf-Lienardy, a consequence of their Conjecture 5.5:
A_TS(2N+3; 1, tau) = A_TS(2N+1; 1+tau, tau). -/
theorem main : ∀ N : ℕ, ∀ τ : ℤ, ats (N + 1) 1 τ = ats N (1 + τ) τ := by
  sorry

end OMA.S_oeis_a005164
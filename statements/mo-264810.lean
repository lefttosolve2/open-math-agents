import Mathlib

/-!
# Determinant of dyadically recursive block matrices

Source: https://mathoverflow.net/questions/264810

Question (MathOverflow 264810, 2017). Define the `2^(n-1) × 2^(n-1)` matrix `A_n` recursively by
`A_1(a_1) = (a_1)` and
`A_n(a_1, …, a_n) = [[A_{n-1}(a_1, …, a_{n-1}), a_n J_{n-1}], [-a_n J_{n-1}, A_{n-1}(a_1, …, a_{n-1})]]`,
where `J_n` is the `2^(n-1) × 2^(n-1)` matrix with ones on the antidiagonal and zeros
elsewhere. Is there a closed formula for `det A_n`?

`main` states the formula found in the comments: for `n ≥ 2`,
`det A_n = (a_1^2 + ⋯ + a_n^2)^(2^(n-2))`, over any commutative ring.

Conventions:
* The rows and columns of a `2^m × 2^m` block matrix are indexed by `Idx m`, where `Idx 0` has
  one element and `Idx (m+1) = Idx m ⊕ Idx m` (first block, then second block), so that block
  matrices are `Matrix.fromBlocks`. In this indexing the antidiagonal matrix is `Anti 0 = 1` and
  `Anti (m+1) = [[0, Anti m], [Anti m, 0]]`.
* `A a m` is `A_{m+1}(a_1, …, a_{m+1})` with `a_i = a (i - 1)`; the statement is for
  `n = m + 2`.
-/

namespace OMA.S_mo_264810

/-- Index type of size `2^m`. -/
def Idx : ℕ → Type
  | 0 => Unit
  | m + 1 => Idx m ⊕ Idx m

instance instFintypeIdx : (m : ℕ) → Fintype (Idx m)
  | 0 => inferInstanceAs (Fintype Unit)
  | m + 1 => letI := instFintypeIdx m; inferInstanceAs (Fintype (Idx m ⊕ Idx m))

instance instDecidableEqIdx : (m : ℕ) → DecidableEq (Idx m)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | m + 1 => letI := instDecidableEqIdx m; inferInstanceAs (DecidableEq (Idx m ⊕ Idx m))

/-- The antidiagonal `2^m × 2^m` matrix. -/
def Anti (R : Type) [CommRing R] : (m : ℕ) → Matrix (Idx m) (Idx m) R
  | 0 => 1
  | m + 1 => Matrix.fromBlocks 0 (Anti R m) (Anti R m) 0

/-- `A a m` is the matrix `A_{m+1}(a 0, …, a m)` of the question. -/
def A {R : Type} [CommRing R] (a : ℕ → R) : (m : ℕ) → Matrix (Idx m) (Idx m) R
  | 0 => Matrix.of fun _ _ => a 0
  | m + 1 => Matrix.fromBlocks (A a m) (a (m + 1) • Anti R m) (-(a (m + 1) • Anti R m)) (A a m)

/-- For `n = m + 2 ≥ 2`, `det A_n = (a_1^2 + ⋯ + a_n^2)^(2^(n-2))`. -/
theorem main :
    ∀ (R : Type) [CommRing R] (a : ℕ → R) (m : ℕ),
      (A a (m + 1)).det = (∑ i ∈ Finset.range (m + 2), a i ^ 2) ^ (2 ^ m) := by
  sorry

end OMA.S_mo_264810

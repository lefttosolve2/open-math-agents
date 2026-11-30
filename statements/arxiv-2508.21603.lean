import Mathlib

/-!
# Change of basis for the abelian part of the centreless BCCA

Lucas Buzaglo, Xiao He, Tuan Anh Pham, Haijun Tan, and Girish S. Vishwa,
*On the boundary Carrollian conformal algebra*, Lemma 4.35.
https://arxiv.org/abs/2508.21603

In the Laurent polynomial realization of the density module, the lemma
expands the new basis vector v n in the normalized old basis Q. The
coefficients are binomial, pairing positive and negative powers of t.
At index zero the normalized old basis uses half of P zero.
-/

namespace OMA.S_arxiv_2508_21603

open LaurentPolynomial

/-- The Laurent coefficient of v n with respect to the generator dt to the power −1. -/
noncomputable def v {K : Type*} [Field K] (n : ℕ) : LaurentPolynomial K :=
  (T 1 + T (-1)) ^ n * (-T 1)

/-- The normalized basis uses one copy of the constant term at index zero. -/
noncomputable def symmetricPower {K : Type*} [Field K] (n : ℕ) : LaurentPolynomial K :=
  if n = 0 then 1 else T (n : ℤ) + T (-(n : ℤ))

/-- The Laurent coefficient of Q n with respect to the same generator. -/
noncomputable def q {K : Type*} [Field K] (n : ℕ) : LaurentPolynomial K :=
  symmetricPower n * (-T 1)

theorem main : ∀ {K : Type} [Field K] [CharZero K] (n : ℕ),
    v (K := K) n = q n +
      ∑ k ∈ Finset.range (n / 2), n.choose (k + 1) • q (n - 2 * (k + 1)) := by
  sorry

end OMA.S_arxiv_2508_21603

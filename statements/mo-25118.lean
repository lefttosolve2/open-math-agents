import Mathlib

/-!
# decomposition of paraunitary matrices

Source: https://mathoverflow.net/questions/25118
Credit: @aysms

Let `R = ℂ[X, X⁻¹, Y, Y⁻¹]` with the conjugation `(z X^a Y^b)^* = z̄ X^{-a} Y^{-b}` (extended
additively). A square matrix `A` over `R` is paraunitary when
`ᵗĀ(X⁻¹, Y⁻¹) A(X, Y) = I`, i.e. the transpose of the entrywise conjugate of `A`, times `A`, is
the identity. The question asks: is it always possible to write such an `A` as a product of
diagonal paraunitary matrices and ordinary (constant) unitary matrices over `ℂ`? (The post notes
this holds in the univariate case.) It is stated here in the affirmative, for every size `n`.

Conventions.
* `R` is `AddMonoidAlgebra ℂ (ℤ × ℤ)`: the basis element at `(a, b)` is the monomial `X^a Y^b`,
  so `R` is exactly the ring of Laurent polynomials in `X, Y` over `ℂ`.
* The conjugation `conj` sends `∑ c_{a,b} X^a Y^b` to `∑ c̄_{a,b} X^{-a} Y^{-b}` (on coefficient
  functions: precompose with negation of the exponent, then conjugate each coefficient).
* A diagonal paraunitary matrix is a diagonal matrix that is paraunitary, i.e. whose diagonal
  entries `d` satisfy `conj d * d = 1`. An ordinary unitary matrix is a matrix of constants
  `U.map (algebraMap ℂ R)` with `U` in `Matrix.unitaryGroup (Fin n) ℂ`.
* "A product of" such matrices is the product of a finite list of them (the empty product being
  the identity).
-/

namespace OMA.S_mo_25118

open Matrix

/-- The ring `ℂ[X, X⁻¹, Y, Y⁻¹]` of Laurent polynomials in two variables. -/
abbrev R := AddMonoidAlgebra ℂ (ℤ × ℤ)

/-- The conjugation `(z X^a Y^b)^* = z̄ X^{-a} Y^{-b}`, extended additively. -/
noncomputable def conj (f : R) : R :=
  AddMonoidAlgebra.ofCoeff
    (Finsupp.mapRange (starRingEnd ℂ) (map_zero _) (Finsupp.mapDomain Neg.neg f.coeff))

/-- `A` is paraunitary: `ᵗĀ(X⁻¹, Y⁻¹) A(X, Y) = I`. -/
def IsParaunitary {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : Prop :=
  (A.map conj)ᵀ * A = 1

/-- A diagonal paraunitary matrix. -/
def IsDiagonalParaunitary {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ d : Fin n → R, M = Matrix.diagonal d ∧ IsParaunitary M

/-- An ordinary unitary matrix over `ℂ`, viewed as a matrix of constants over `R`. -/
def IsConstantUnitary {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ, M = U.map (algebraMap ℂ R)

/-- Every paraunitary matrix over `ℂ[X, X⁻¹, Y, Y⁻¹]` is a product of diagonal paraunitary
matrices and ordinary unitary matrices. -/
theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) R), IsParaunitary A →
    ∃ l : List (Matrix (Fin n) (Fin n) R),
      (∀ M ∈ l, IsDiagonalParaunitary M ∨ IsConstantUnitary M) ∧ A = l.prod := by
  sorry

end OMA.S_mo_25118

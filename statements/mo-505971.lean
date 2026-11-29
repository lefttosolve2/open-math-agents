import Mathlib

/-!
# Subsets of SL_2(Z) closed under inverse, conjugation, and transpose

Source: https://mathoverflow.net/questions/505971
Credit: @zarnab222-dev

In G = SL_2(Z) a subset is triply good if it is closed under inverse, transpose and
conjugation by G. The question considers B = {B in G : Tr(B) = 2} and asserts: B is in B if and
only if B = A T A^(-1) with T triangular; from here B is closed under conjugation and inverse,
and since the transpose of a triangular matrix is triangular, also under transpose.
Stated here: B is triply good, and every element of B has the form A T A^(-1) with A, T in G
and T upper or lower triangular. The converse direction of the quoted equivalence is not
stated: read literally it fails for T = -I, which is triangular with trace -2.
-/

namespace OMA.S_mo_505971

/-- The set of trace-2 elements of `SL(2, ℤ)`. -/
def calB : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
  {B | Matrix.trace (B : Matrix (Fin 2) (Fin 2) ℤ) = 2}

/-- Closed under inverse, transpose and conjugation by `SL(2, ℤ)`. -/
def IsTriplyGood (S : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)) : Prop :=
  (∀ B ∈ S, B⁻¹ ∈ S) ∧ (∀ B ∈ S, Matrix.SpecialLinearGroup.transpose B ∈ S) ∧
    (∀ A : Matrix.SpecialLinearGroup (Fin 2) ℤ, ∀ B ∈ S, A * B * A⁻¹ ∈ S)

/-- Upper or lower triangular. -/
def IsTriangular (T : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Prop :=
  (T : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 ∨ (T : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0

theorem main : IsTriplyGood calB ∧
    ∀ B ∈ calB, ∃ A T : Matrix.SpecialLinearGroup (Fin 2) ℤ, IsTriangular T ∧ B = A * T * A⁻¹ := by
  sorry

end OMA.S_mo_505971

import Mathlib

/-!
# The inverse of a transpose is the transpose of the inverse

The question asks for a proof that `(Aᵀ)⁻¹ = (A⁻¹)ᵀ` whenever `A` is invertible.
Formalized here: for a square real matrix `A` with nonzero determinant, `(Aᵀ)⁻¹ = (A⁻¹)ᵀ`.

Source: https://math.stackexchange.com/questions/389021
-/

namespace OMA.S_mse_389021

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsUnit A.det →
    (Matrix.transpose A)⁻¹ = Matrix.transpose (A⁻¹) := by
  sorry

end OMA.S_mse_389021

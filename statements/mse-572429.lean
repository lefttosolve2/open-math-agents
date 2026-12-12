import Mathlib

/-!
# An eigenvector of an invertible A is an eigenvector of A⁻¹ with eigenvalue 1/λ

The question: if `A` is invertible and `Av = λv` with `v ≠ 0`, prove that `λ ≠ 0` and that `v` is also an eigenvector of `A⁻¹`, and find the eigenvalue. Formalized for real `n × n` matrices: `λ ≠ 0` and `A⁻¹v = λ⁻¹v`. Applying `A⁻¹` gives `v = λ A⁻¹v`, which forces `λ ≠ 0` and then `A⁻¹v = λ⁻¹v`.

Source: https://math.stackexchange.com/questions/572429
-/

namespace OMA.S_mse_572429

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (l : ℝ) (v : Fin n → ℝ), IsUnit A.det → v ≠ 0 → Matrix.mulVec A v = l • v → l ≠ 0 ∧ Matrix.mulVec A⁻¹ v = l⁻¹ • v := by
  sorry

end OMA.S_mse_572429

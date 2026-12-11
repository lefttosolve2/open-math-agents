import Mathlib

/-!
# The inverse of an invertible skew-symmetric matrix is skew-symmetric

The question: if `A` is an invertible skew-symmetric matrix, prove `A⁻¹` is also skew-symmetric. Formalized for real `n × n` matrices.

Source: https://math.stackexchange.com/questions/368123
-/

namespace OMA.S_mse_368123

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsUnit A.det → A.transpose = -A → (A⁻¹).transpose = -A⁻¹ := by
  sorry

end OMA.S_mse_368123

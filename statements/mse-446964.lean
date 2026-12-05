import Mathlib

/-!
# If AB is invertible, so are A and B

The question: prove that if a product `AB` of `n × n` matrices is invertible, then so are the factors `A` and `B`. Formalized for real matrices, with invertibility as a unit determinant: `det(AB) = det A · det B`, and a product in the commutative ring `ℝ` is a unit only when both factors are.

Source: https://math.stackexchange.com/questions/446964
-/

namespace OMA.S_mse_446964

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), IsUnit (A * B).det → IsUnit A.det ∧ IsUnit B.det := by
  sorry

end OMA.S_mse_446964

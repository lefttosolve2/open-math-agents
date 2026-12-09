import Mathlib

/-!
# If A²⁰¹⁴ is invertible, then A is invertible

The question: prove that if `A^{2014}` is invertible, then `A` is also invertible. Stated for real `n × n` matrices. `det(A^{2014}) = (det A)^{2014}` is a unit, so `det A` is a unit.

Source: https://math.stackexchange.com/questions/711342
-/

namespace OMA.S_mse_711342

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsUnit (A ^ 2014) → IsUnit A := by
  sorry

end OMA.S_mse_711342

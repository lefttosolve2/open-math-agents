import Mathlib

/-!
# If A + I is invertible, then (A + I)⁻¹ and I − A commute

The question: let `A + I` be invertible; show that `(A + I)⁻¹` and `I − A` commute. Stated for real `n × n` matrices. `(I − A)(A + I) = I − A² = (A + I)(I − A)`; multiplying by `(A + I)⁻¹` on both sides gives the claim.

Source: https://math.stackexchange.com/questions/2504965
-/

namespace OMA.S_mse_2504965

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsUnit (A + 1) → (A + 1)⁻¹ * (1 - A) = (1 - A) * (A + 1)⁻¹ := by
  sorry

end OMA.S_mse_2504965

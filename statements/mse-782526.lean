import Mathlib

/-!
# If A, B and A + B are invertible, so is A⁻¹ + B⁻¹

The question asks: if `A`, `B` are invertible `n × n` real matrices and `A + B` is invertible, prove that `A^{-1} + B^{-1}` is invertible.

Source: https://math.stackexchange.com/questions/782526
-/

namespace OMA.S_mse_782526

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), IsUnit A → IsUnit B → IsUnit (A + B) → IsUnit (A⁻¹ + B⁻¹) := by
  sorry

end OMA.S_mse_782526

import Mathlib

/-!
# Strict AM-GM for two distinct reals

The question asks to show that `a₁ ≠ a₂` implies `((a₁ + a₂)/2)^2 > a₁ a₂`.
Formalized here for real numbers.

Source: https://math.stackexchange.com/questions/722597
-/

namespace OMA.S_mse_722597

theorem main : ∀ a b : ℝ, a ≠ b → ((a + b) / 2) ^ 2 > a * b := by
  sorry

end OMA.S_mse_722597

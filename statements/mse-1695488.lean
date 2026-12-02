import Mathlib

/-!
# The inverse of a positive real number is positive

The question asks how to show that the multiplicative inverse of a positive real number is positive.
Formalized here: for real `x > 0`, `x⁻¹ > 0`.

Source: https://math.stackexchange.com/questions/1695488
-/

namespace OMA.S_mse_1695488

theorem main : ∀ x : ℝ, 0 < x → 0 < x⁻¹ := by
  sorry

end OMA.S_mse_1695488

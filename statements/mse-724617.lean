import Mathlib

/-!
# x² + y² + z² ≥ √2 x (z + y)

The question asks for a proof of `x² + y² + z² ≥ √2 x (z + y)`.
Formalized here: for all real `x, y, z`.

Source: https://math.stackexchange.com/questions/724617
-/

namespace OMA.S_mse_724617

theorem main : ∀ x y z : ℝ, Real.sqrt 2 * x * (z + y) ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
  sorry

end OMA.S_mse_724617

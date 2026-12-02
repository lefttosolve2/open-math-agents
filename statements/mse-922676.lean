import Mathlib

/-!
# (1 - sin a)x² - 2x cos a + 1 + sin a ≥ 0

The question asks to prove `(1 - sin a) x^2 - 2 x cos a + 1 + sin a ≥ 0`.
Formalized here for all real `a` and `x`.

Source: https://math.stackexchange.com/questions/922676
-/

namespace OMA.S_mse_922676

theorem main : ∀ a x : ℝ, (1 - Real.sin a) * x ^ 2 - 2 * x * Real.cos a + 1 + Real.sin a ≥ 0 := by
  sorry

end OMA.S_mse_922676

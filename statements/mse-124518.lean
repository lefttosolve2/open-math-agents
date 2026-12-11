import Mathlib

/-!
# (a+b)^2 >= 4ab

The question asks to prove `(a+b)^2 ≥ 4ab`.
Formalized here for all real `a, b`.

Source: https://math.stackexchange.com/questions/124518
-/

namespace OMA.S_mse_124518

theorem main : ∀ a b : ℝ, 4 * a * b ≤ (a + b) ^ 2 := by
  sorry

end OMA.S_mse_124518

import Mathlib

/-!
# a² + b² ≥ 2ab

The question asks for a proof of `a² + b² ≥ 2ab`.
Formalized here: for real `a, b`.

Source: https://math.stackexchange.com/questions/3490744
-/

namespace OMA.S_mse_3490744

theorem main : ∀ a b : ℝ, 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  sorry

end OMA.S_mse_3490744

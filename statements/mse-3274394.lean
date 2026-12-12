import Mathlib

/-!
# b ≤ sqrt(a² + b²)

The question asks to prove `b ≤ sqrt(a² + b²)`.
Formalized here for all real `a b`.

Source: https://math.stackexchange.com/questions/3274394
-/

namespace OMA.S_mse_3274394

theorem main : ∀ a b : ℝ, b ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  sorry

end OMA.S_mse_3274394

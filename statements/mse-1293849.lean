import Mathlib

/-!
# 2ab ≤ a² + b²

The question asks how to prove `2ab ≤ a² + b²`.
Formalized here: for all real `a, b`, `2 * a * b ≤ a ^ 2 + b ^ 2`.

Source: https://math.stackexchange.com/questions/1293849
-/

namespace OMA.S_mse_1293849

theorem main : ∀ a b : ℝ, 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  sorry

end OMA.S_mse_1293849

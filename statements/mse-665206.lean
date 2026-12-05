import Mathlib

/-!
# ((x+y)/2)^2 ≤ (x²+y²)/2

The question asks for a proof that `((x+y)/2)^2 ≤ (x²+y²)/2` for real `x, y`.
Formalized here: for all real `x y`, `((x + y) / 2) ^ 2 ≤ (x ^ 2 + y ^ 2) / 2`.

Source: https://math.stackexchange.com/questions/665206
-/

namespace OMA.S_mse_665206

theorem main : ∀ x y : ℝ, ((x + y) / 2) ^ 2 ≤ (x ^ 2 + y ^ 2) / 2 := by
  sorry

end OMA.S_mse_665206

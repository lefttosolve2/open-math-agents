import Mathlib

/-!
# Real solutions of (x^2 - 2x + 2)^2 - 2(x^2 - 2x + 2) + 2 = x

The question asks for the real solutions of `(x^2 - 2x + 2)^2 - 2(x^2 - 2x + 2) + 2 = x`.
Formalized here: the equation holds iff `x = 1` or `x = 2`.

Source: https://math.stackexchange.com/questions/834867
-/

namespace OMA.S_mse_834867

theorem main : ∀ x : ℝ, (x ^ 2 - 2 * x + 2) ^ 2 - 2 * (x ^ 2 - 2 * x + 2) + 2 = x ↔ (x = 1 ∨ x = 2) := by
  sorry

end OMA.S_mse_834867

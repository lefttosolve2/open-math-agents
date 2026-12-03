import Mathlib

/-!
# a² + b² = 2 implies a + b ≤ 2

The question asks for a proof that `a + b ≤ 2` given `a² + b² = 2`.
Formalized here: for real `a, b`.

Source: https://math.stackexchange.com/questions/2034351
-/

namespace OMA.S_mse_2034351

theorem main : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 2 → a + b ≤ 2 := by
  sorry

end OMA.S_mse_2034351

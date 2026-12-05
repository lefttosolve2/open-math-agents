import Mathlib

/-!
# (a + b)/(1 + a + b) ≤ a/(1 + a) + b/(1 + b) for a, b ≥ 0

The question asks how to prove that `(a + b)/(1 + a + b) ≤ a/(1 + a) + b/(1 + b)` for non-negative `a`, `b`.
Formalized here for real `a, b ≥ 0`.

Source: https://math.stackexchange.com/questions/2595966
-/

namespace OMA.S_mse_2595966

theorem main : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) / (1 + a + b) ≤ a / (1 + a) + b / (1 + b) := by
  sorry

end OMA.S_mse_2595966

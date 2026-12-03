import Mathlib

/-!
# Weighted AM-GM: a^α b^(1-α) ≤ α a + (1-α) b

The question asks to prove `a^α b^(1-α) ≤ α a + (1-α) b` for `a, b > 0` and `0 < α < 1`.
Formalized here with real powers.

Source: https://math.stackexchange.com/questions/594135
-/

namespace OMA.S_mse_594135

theorem main : ∀ a b α : ℝ, 0 < a → 0 < b → 0 < α → α < 1 → a ^ α * b ^ (1 - α) ≤ α * a + (1 - α) * b := by
  sorry

end OMA.S_mse_594135

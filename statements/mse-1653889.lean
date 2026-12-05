import Mathlib

/-!
# 1 < b < a ⟹ bᵇ < aᵃ

The question asks whether, for real numbers `a, b > 1`, `a > b` implies `aᵃ > bᵇ`.
Formalized here with real powers.

Source: https://math.stackexchange.com/questions/1653889
-/

namespace OMA.S_mse_1653889

theorem main : ∀ a b : ℝ, 1 < a → 1 < b → b < a → b ^ b < a ^ a := by
  sorry

end OMA.S_mse_1653889

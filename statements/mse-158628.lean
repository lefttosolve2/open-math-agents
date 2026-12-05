import Mathlib

/-!
# 2^a + 3^b < 3a + 4b for a, b ∈ (0, 1) with a + b > 1

The question: let `a, b ∈ (0, 1)` with `a + b > 1`. Prove `2^a + 3^b < 3a + 4b`.

Source: https://math.stackexchange.com/questions/158628
-/

namespace OMA.S_mse_158628

theorem main : ∀ a b : ℝ, 0 < a → a < 1 → 0 < b → b < 1 → 1 < a + b → (2 : ℝ) ^ a + (3 : ℝ) ^ b < 3 * a + 4 * b := by
  sorry

end OMA.S_mse_158628

import Mathlib

/-!
# a + b + c = 0 implies 8^a + 8^b + 8^c ≥ 2^a + 2^b + 2^c

The question: for real `a, b, c` with `a + b + c = 0`, prove `8^a + 8^b + 8^c ≥ 2^a + 2^b + 2^c`.

Source: https://math.stackexchange.com/questions/1083277
-/

namespace OMA.S_mse_1083277

theorem main : ∀ a b c : ℝ, a + b + c = 0 → (2 : ℝ) ^ a + (2 : ℝ) ^ b + (2 : ℝ) ^ c ≤ (8 : ℝ) ^ a + (8 : ℝ) ^ b + (8 : ℝ) ^ c := by
  sorry

end OMA.S_mse_1083277

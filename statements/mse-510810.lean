import Mathlib

/-!
# If −1 < a, b < 1, then −1 < (a + b)/(1 + ab) < 1

The question: if `−1 < a < 1` and `−1 < b < 1`, prove that `(a + b)/(1 + ab)` is between `−1` and `1`. Here `1 + ab > 0`, and the two bounds are `(1 + a)(1 + b) > 0` and `(1 − a)(1 − b) > 0`.

Source: https://math.stackexchange.com/questions/510810
-/

namespace OMA.S_mse_510810

theorem main : ∀ a b : ℝ, -1 < a → a < 1 → -1 < b → b < 1 → -1 < (a + b) / (1 + a * b) ∧ (a + b) / (1 + a * b) < 1 := by
  sorry

end OMA.S_mse_510810

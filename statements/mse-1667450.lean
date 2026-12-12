import Mathlib

/-!
# (n+1)a^n < (b^{n+1} - a^{n+1})/(b - a) < (n+1)b^n for 0 < a < b

The question asks to show `(n + 1)a^n < (b^{n+1} - a^{n+1})/(b - a) < (n + 1)b^n`.
Formalized for real `0 < a < b` and natural `n ≥ 1` (for `n = 0` all three sides equal 1).

Source: https://math.stackexchange.com/questions/1667450
-/

namespace OMA.S_mse_1667450

theorem main : ∀ (a b : ℝ) (n : ℕ), 0 < a → a < b → 1 ≤ n → ((n : ℝ) + 1) * a ^ n < (b ^ (n + 1) - a ^ (n + 1)) / (b - a) ∧ (b ^ (n + 1) - a ^ (n + 1)) / (b - a) < ((n : ℝ) + 1) * b ^ n := by
  sorry

end OMA.S_mse_1667450

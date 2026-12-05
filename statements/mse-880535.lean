import Mathlib

/-!
# 1 - x^2/n <= (1 + x/n)^n (1 - x/n)^n for n > |x|

The question asks to prove `1 - x²/n ≤ (1 + x/n)ⁿ·(1 - x/n)ⁿ` when `n > |x|`, `x ∈ ℝ`, `n ∈ ℕ`.
Formalized here exactly so.

Source: https://math.stackexchange.com/questions/880535
-/

namespace OMA.S_mse_880535

theorem main : ∀ (n : ℕ) (x : ℝ), |x| < n → 1 - x ^ 2 / n ≤ (1 + x / n) ^ n * (1 - x / n) ^ n := by
  sorry

end OMA.S_mse_880535

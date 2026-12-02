import Mathlib

/-!
# The sum of x * a^(x-1) for |a| < 1

The question asks for the value of the partial and full sum `∑_{x=1}^∞ x a^(x-1)`.
Formalized here: for real `a` with `|a| < 1`, `∑_{n≥0} (n+1) a^n = 1 / (1-a)²`.

Source: https://math.stackexchange.com/questions/1570180
-/

namespace OMA.S_mse_1570180

theorem main : ∀ a : ℝ, |a| < 1 → ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * a ^ n = 1 / (1 - a) ^ 2 := by
  sorry

end OMA.S_mse_1570180

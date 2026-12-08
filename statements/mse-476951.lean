import Mathlib

/-!
# The only real root of x³ − 6x² + 6x − 2 = 0 is 2 + ∛4 + ∛2

The question: find the real solution of `x³ − 6x² + 6x − 2 = 0`, known to be `2 + 2^(2/3) + 2^(1/3)`, without Cardano. Stated: a real `x` solves the equation if and only if `x = 2 + 2^(2/3) + 2^(1/3)`. With `u = x − 2` the equation is `u³ = 6u + 6`, and `u₀ = t + t²` (`t = ∛2`) satisfies it since `(t + t²)³ = 2 + 6t + 6t² + 4`. The other factor `u² + u₀u + u₀² − 6` has discriminant `24 − 3u₀² < 0` because `u₀ > 2.84`, so there is no other real root.

Source: https://math.stackexchange.com/questions/476951
-/

namespace OMA.S_mse_476951

theorem main : ∀ x : ℝ, x ^ 3 - 6 * x ^ 2 + 6 * x - 2 = 0 ↔ x = 2 + (2 : ℝ) ^ ((2 : ℝ) / 3) + (2 : ℝ) ^ ((1 : ℝ) / 3) := by
  sorry

end OMA.S_mse_476951

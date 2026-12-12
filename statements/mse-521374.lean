import Mathlib

/-!
# 4^(9x − 4) = 3^(9x − 4) exactly when x = 4/9

The question: solve `4^(9x − 4) = 3^(9x − 4)`. Stated over the reals: the equation holds if and only if `x = 4/9`. With `t = 9x − 4`: for `t > 0`, `3^t < 4^t`; for `t < 0`, `4^t < 3^t`; so the two sides agree only at `t = 0`.

Source: https://math.stackexchange.com/questions/521374
-/

namespace OMA.S_mse_521374

theorem main : ∀ x : ℝ, (4 : ℝ) ^ (9 * x - 4) = (3 : ℝ) ^ (9 * x - 4) ↔ x = 4 / 9 := by
  sorry

end OMA.S_mse_521374

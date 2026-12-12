import Mathlib

/-!
# For positive X + Y = 10 the maximum of X^3 Y^2 is 3456

The question asks: if `X + Y = 10` with `X, Y` positive, what is the maximum value of `X^3 Y^2`?
Formalized here over the reals: `3456` (at `X = 6`, `Y = 4`) is the greatest value.

Source: https://math.stackexchange.com/questions/975293
-/

namespace OMA.S_mse_975293

theorem main : IsGreatest {p : ℝ | ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x + y = 10 ∧ p = x ^ 3 * y ^ 2} 3456 := by
  sorry

end OMA.S_mse_975293

import Mathlib

/-!
# 1/x^2 + 1/y^2 + 1/z^2 >= 27 when x + y + z = 1

The question asks to prove `1/x^2 + 1/y^2 + 1/z^2 ≥ 27` given `x + y + z = 1`, using the bound `(x+y+z)(1/x + 1/y + 1/z) ≥ 9`.
Formalized here for positive reals `x, y, z` (the question works with that bound, which needs positivity; the claim fails without it).

Source: https://math.stackexchange.com/questions/507730
-/

namespace OMA.S_mse_507730

theorem main : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → x + y + z = 1 → 27 ≤ 1 / x ^ 2 + 1 / y ^ 2 + 1 / z ^ 2 := by
  sorry

end OMA.S_mse_507730

import Mathlib

/-!
# If x + y = 2 then xy(x² + y²) ≤ 2

The question asks: two real numbers `x` and `y` satisfy `x + y = 2`; show `xy(x² + y²) ≤ 2`.

Source: https://math.stackexchange.com/questions/1789868
-/

namespace OMA.S_mse_1789868

theorem main : ∀ x y : ℝ, x + y = 2 → x * y * (x ^ 2 + y ^ 2) ≤ 2 := by
  sorry

end OMA.S_mse_1789868

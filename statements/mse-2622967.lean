import Mathlib

/-!
# No nonzero integers with x + y + z = 0 and 1/x + 1/y + 1/z = 0

The question asks to prove that there are no integers `x, y, z` with `x + y + z = 0` and `1/x + 1/y + 1/z = 0`. The reciprocals only make sense for nonzero `x, y, z`, so they are assumed nonzero; the reciprocal sum is taken in `ℚ`.

Source: https://math.stackexchange.com/questions/2622967
-/

namespace OMA.S_mse_2622967

theorem main : ∀ x y z : ℤ, x ≠ 0 → y ≠ 0 → z ≠ 0 → x + y + z = 0 → (1 / x + 1 / y + 1 / z : ℚ) ≠ 0 := by
  sorry

end OMA.S_mse_2622967

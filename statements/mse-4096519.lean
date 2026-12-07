import Mathlib

/-!
# x² + 3y² = 8 has no integer solutions

The question: prove there are no integers `x, y` with `x² + 3y² = 8`, by cases. Then `|y| ≤ 1` and `|x| ≤ 2`, and none of the fifteen pairs works.

Source: https://math.stackexchange.com/questions/4096519
-/

namespace OMA.S_mse_4096519

theorem main : ¬ ∃ x y : ℤ, x ^ 2 + 3 * y ^ 2 = 8 := by
  sorry

end OMA.S_mse_4096519

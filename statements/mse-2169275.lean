import Mathlib

/-!
# x ≤ 2 implies 2^x > x

The question: given real `x ≤ 2`, prove `2^x > x` (real power).

Source: https://math.stackexchange.com/questions/2169275
-/

namespace OMA.S_mse_2169275

theorem main : ∀ x : ℝ, x ≤ 2 → x < (2 : ℝ) ^ x := by
  sorry

end OMA.S_mse_2169275

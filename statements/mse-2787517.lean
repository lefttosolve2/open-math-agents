import Mathlib

/-!
# 1/(1 - x/(3-x) + x/(4-x)) = 1 + (1/2)(1/(2-x) - 3/(6-x))

The question asks to show that `1/(1 - x/(3-x) + x/(4-x))` equals `1 + (1/2)(1/(2-x) - 3/(6-x))`.
Formalized here for real `x` where every fraction is defined: `x ≠ 2, 3, 4, 6` (the inner denominator equals `(2-x)(6-x)/((3-x)(4-x))`).

Source: https://math.stackexchange.com/questions/2787517
-/

namespace OMA.S_mse_2787517

theorem main : ∀ x : ℝ, x ≠ 2 → x ≠ 3 → x ≠ 4 → x ≠ 6 → 1 / (1 - x / (3 - x) + x / (4 - x)) = 1 + 1 / 2 * (1 / (2 - x) - 3 / (6 - x)) := by
  sorry

end OMA.S_mse_2787517

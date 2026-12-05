import Mathlib

/-!
# 1 < x² − xy + y² < 2 ⟹ 2/9 < x⁴ + y⁴ < 8

The question: `x` and `y` are real numbers with `1 < x² − xy + y² < 2`; show that `2/9 < x⁴ + y⁴ < 8`. Formalized here is this first claim; the follow-up about `x^(2^n) + y^(2^n)` is not part of the statement.

Source: https://math.stackexchange.com/questions/1145506
-/

namespace OMA.S_mse_1145506

theorem main : ∀ x y : ℝ, 1 < x ^ 2 - x * y + y ^ 2 → x ^ 2 - x * y + y ^ 2 < 2 → 2 / 9 < x ^ 4 + y ^ 4 ∧ x ^ 4 + y ^ 4 < 8 := by
  sorry

end OMA.S_mse_1145506

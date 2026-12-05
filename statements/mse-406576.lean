import Mathlib

/-!
# log_x a + log_y a = 4 log_{xy} a with x, y in (0, 1) forces x = y

The question asks to prove that if `x, y ∈ (0, 1)` and some positive `a ≠ 1` satisfies `log_x a + log_y a = 4 log_{xy} a`, then `x = y`.
Formalized here with `Real.logb x a` for `log_x a`.

Source: https://math.stackexchange.com/questions/406576
-/

namespace OMA.S_mse_406576

theorem main : ∀ x y a : ℝ, 0 < x → x < 1 → 0 < y → y < 1 → 0 < a → a ≠ 1 → Real.logb x a + Real.logb y a = 4 * Real.logb (x * y) a → x = y := by
  sorry

end OMA.S_mse_406576

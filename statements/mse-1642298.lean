import Mathlib

/-!
# Find all F with F(x) + F((x-1)/x) = 1 + x

The question asks for the function `F`, defined for real `x ≠ 0, 1`, satisfying `F(x) + F((x-1)/x) = 1 + x`.
Formalized here for `F : ℝ → ℝ` (values at `0` and `1` are unconstrained): the equation holds for all `x ≠ 0, 1` iff `F(x) = (x³ - x² - 1)/(2x(x-1))` for all `x ≠ 0, 1`.

Source: https://math.stackexchange.com/questions/1642298
-/

namespace OMA.S_mse_1642298

theorem main : ∀ F : ℝ → ℝ, (∀ x : ℝ, x ≠ 0 → x ≠ 1 → F x + F ((x - 1) / x) = 1 + x) ↔ (∀ x : ℝ, x ≠ 0 → x ≠ 1 → F x = (x ^ 3 - x ^ 2 - 1) / (2 * x * (x - 1))) := by
  sorry

end OMA.S_mse_1642298

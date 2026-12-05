import Mathlib

/-!
# Least a and b for ax² - bx + c = 0 with two distinct roots in (0, 1)

The question asks for the least positive integers `a` and `b` such that some quadratic `ax² - bx + c = 0` with `a, b, c` positive integers has two distinct real roots in `(0, 1)`.
Formalized here as two statements: the least such `a` is `5`, and the least such `b` is `5` (both attained by `5x² - 5x + 1`).

Source: https://math.stackexchange.com/questions/2010701
-/

namespace OMA.S_mse_2010701

theorem main : IsLeast {a : ℕ | 0 < a ∧ ∃ b c : ℕ, 0 < b ∧ 0 < c ∧ ∃ x y : ℝ, x ≠ y ∧ 0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧ (a : ℝ) * x ^ 2 - b * x + c = 0 ∧ (a : ℝ) * y ^ 2 - b * y + c = 0} 5 ∧ IsLeast {b : ℕ | 0 < b ∧ ∃ a c : ℕ, 0 < a ∧ 0 < c ∧ ∃ x y : ℝ, x ≠ y ∧ 0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧ (a : ℝ) * x ^ 2 - b * x + c = 0 ∧ (a : ℝ) * y ^ 2 - b * y + c = 0} 5 := by
  sorry

end OMA.S_mse_2010701

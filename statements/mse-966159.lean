import Mathlib

/-!
# Unit vectors with unit midpoint norm are equal

The question asks to show that if `x, y` are unit vectors in `ℝ^n` with `‖(x+y)/2‖ = 1` then `x = y`.
Formalized here: for `x y : EuclideanSpace ℝ (Fin n)` with `‖x‖ = 1`, `‖y‖ = 1` and `‖(1/2 : ℝ) • (x + y)‖ = 1`, `x = y`.

Source: https://math.stackexchange.com/questions/966159
-/

namespace OMA.S_mse_966159

theorem main : ∀ (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)), ‖x‖ = 1 → ‖y‖ = 1 → ‖(1 / 2 : ℝ) • (x + y)‖ = 1 → x = y := by
  sorry

end OMA.S_mse_966159

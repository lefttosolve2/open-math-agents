import Mathlib

/-!
# Inverse of f(x) = (5x+1)/(x-2)

The question asks for the inverse function of the bijection `f(x) = (5x+1)/(x-2)` from `ℝ∖{2}` to `ℝ∖{5}`.
Formalized here: with `g(y) = (2y+1)/(y-5)`, `g (f x) = x` for `x ≠ 2` and `f (g y) = y` for `y ≠ 5`.

Source: https://math.stackexchange.com/questions/2030996
-/

namespace OMA.S_mse_2030996

theorem main : (∀ x : ℝ, x ≠ 2 → (2 * ((5 * x + 1) / (x - 2)) + 1) / ((5 * x + 1) / (x - 2) - 5) = x) ∧ (∀ y : ℝ, y ≠ 5 → (5 * ((2 * y + 1) / (y - 5)) + 1) / ((2 * y + 1) / (y - 5) - 2) = y) := by
  sorry

end OMA.S_mse_2030996

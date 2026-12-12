import Mathlib

/-!
# If x > 2, then y + 1/y = x has a real solution

The question: for real `x > 2`, there is a real `y` with `y + 1/y = x`. Take `y = (x + √(x² − 4))/2`, a root of `y² − xy + 1 = 0`; then `y(x − y) = 1`, so `1/y = x − y`.

Source: https://math.stackexchange.com/questions/3305557
-/

namespace OMA.S_mse_3305557

theorem main : ∀ x : ℝ, 2 < x → ∃ y : ℝ, y + 1 / y = x := by
  sorry

end OMA.S_mse_3305557

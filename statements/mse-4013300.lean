import Mathlib

/-!
# Minimum of (x^2 + x + 1)/(x^2 - x + 1)

The question asks for the minimum value of `f(x) = (x² + x + 1)/(x² − x + 1)`.
Formalized here: `1/3` is the least value taken by `f` over the reals.

Source: https://math.stackexchange.com/questions/4013300
-/

namespace OMA.S_mse_4013300

theorem main : IsLeast {y : ℝ | ∃ x : ℝ, y = (x ^ 2 + x + 1) / (x ^ 2 - x + 1)} (1 / 3) := by
  sorry

end OMA.S_mse_4013300

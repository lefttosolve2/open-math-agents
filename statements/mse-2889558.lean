import Mathlib

/-!
# The real root of x^3 - 6x^2 + 13x - 12

The question asks for the roots of `x^3 - 6x^2 + 13x - 12`.
Formalized here: over the reals, the only root is `x = 3` (the other two roots are complex).

Source: https://math.stackexchange.com/questions/2889558
-/

namespace OMA.S_mse_2889558

theorem main : ∀ x : ℝ, x ^ 3 - 6 * x ^ 2 + 13 * x - 12 = 0 ↔ x = 3 := by
  sorry

end OMA.S_mse_2889558

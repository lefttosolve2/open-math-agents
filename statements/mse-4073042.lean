import Mathlib

/-!
# If 6x² + 2xy + 6y² = 9 then the maximum of x² + y² is 9/5

The question asks for the maximum value of `x² + y²` over real `x, y` with `6x² + 2xy + 6y² = 9`; the answer is `9/5`.
Formalized here as `IsGreatest` of the set of values `x² + y²`.

Source: https://math.stackexchange.com/questions/4073042
-/

namespace OMA.S_mse_4073042

theorem main : IsGreatest {s : ℝ | ∃ x y : ℝ, 6 * x ^ 2 + 2 * x * y + 6 * y ^ 2 = 9 ∧ s = x ^ 2 + y ^ 2} (9 / 5) := by
  sorry

end OMA.S_mse_4073042

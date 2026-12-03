import Mathlib

/-!
# Minimum of a² + b² + c² given 5a + 2b + 3c = 10

The question asks for the minimum of `a² + b² + c²` given `5a + 2b + 3c = 10`; it is `50/19`.
Formalized here: `a² + b² + c² ≥ 50/19` under the constraint.

Source: https://math.stackexchange.com/questions/470375
-/

namespace OMA.S_mse_470375

theorem main : ∀ a b c : ℝ, 5 * a + 2 * b + 3 * c = 10 → 50 / 19 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  sorry

end OMA.S_mse_470375

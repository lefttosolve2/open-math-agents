import Mathlib

/-!
# A bound for |x^2 y^3 / (x^4 + y^4)|

The question asks to prove that `|x^2 y^3 / (x^4 + y^4)| ≤ |x| + |y|` for real `x`, `y`.
Formalized for all real `x`, `y`; at `x = y = 0` the quotient is `0` under Lean's division convention, and the bound still holds.

Source: https://math.stackexchange.com/questions/250962
-/

namespace OMA.S_mse_250962

theorem main : ∀ x y : ℝ, |x ^ 2 * y ^ 3 / (x ^ 4 + y ^ 4)| ≤ |x| + |y| := by
  sorry

end OMA.S_mse_250962

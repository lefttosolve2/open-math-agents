import Mathlib

/-!
# |x| + |y| ≤ sqrt(2(x² + y²))

The question asks for a proof that `|x| + |y| ≤ √(2(x²+y²))`.
Formalized here: for real `x, y`.

Source: https://math.stackexchange.com/questions/1646036
-/

namespace OMA.S_mse_1646036

theorem main : ∀ x y : ℝ, |x| + |y| ≤ Real.sqrt (2 * (x ^ 2 + y ^ 2)) := by
  sorry

end OMA.S_mse_1646036

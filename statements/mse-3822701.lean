import Mathlib

/-!
# All a with 3x^2 + y^2 >= -ax(x+y) for all real x, y

The question asks for all `a` such that `3x² + y² ≥ -ax(x+y)` holds for all real `x, y`.
Formalized here: the set of such real `a` is `[-2, 6]`.

Source: https://math.stackexchange.com/questions/3822701
-/

namespace OMA.S_mse_3822701

theorem main : {a : ℝ | ∀ x y : ℝ, -a * x * (x + y) ≤ 3 * x ^ 2 + y ^ 2} = Set.Icc (-2) 6 := by
  sorry

end OMA.S_mse_3822701

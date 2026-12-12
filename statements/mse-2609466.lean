import Mathlib

/-!
# The square root of y^2 is |y|

The question asks whether the square root of `y^2` is `y` for every real `y` (it is `|y|`).
Formalized here: `√(y^2) = |y|` for all real `y`.

Source: https://math.stackexchange.com/questions/2609466
-/

namespace OMA.S_mse_2609466

theorem main : ∀ y : ℝ, Real.sqrt (y ^ 2) = |y| := by
  sorry

end OMA.S_mse_2609466

import Mathlib

/-!
# Triangle inequality for d(x, y) = sqrt|x - y|

The question asks for a proof of the triangle inequality for `d(x,y) = √|x-y|`.
Formalized here: `√|x-z| ≤ √|x-y| + √|y-z|`.

Source: https://math.stackexchange.com/questions/738024
-/

namespace OMA.S_mse_738024

theorem main : ∀ x y z : ℝ, Real.sqrt |x - z| ≤ Real.sqrt |x - y| + Real.sqrt |y - z| := by
  sorry

end OMA.S_mse_738024

import Mathlib

/-!
# If xy = 0 then x = 0 or y = 0

The question asks for a proof that if `xy = 0` then `x = 0` or `y = 0`.
Formalized here: for real `x, y`, that implication.

Source: https://math.stackexchange.com/questions/480893
-/

namespace OMA.S_mse_480893

theorem main : ∀ x y : ℝ, x * y = 0 → x = 0 ∨ y = 0 := by
  sorry

end OMA.S_mse_480893

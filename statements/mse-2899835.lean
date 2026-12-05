import Mathlib

/-!
# If 0 < x < y then x < (x + y)/2 < y

The question asks: if `0 < x < y`, show that `x < (x + y)/2 < y`.
Formalized here for reals.

Source: https://math.stackexchange.com/questions/2899835
-/

namespace OMA.S_mse_2899835

theorem main : ∀ x y : ℝ, 0 < x → x < y → x < (x + y) / 2 ∧ (x + y) / 2 < y := by
  sorry

end OMA.S_mse_2899835

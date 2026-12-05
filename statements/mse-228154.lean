import Mathlib

/-!
# ((x + 2/x)/2)² > 2 when x² > 2

The question asks to show `((1/2)(x + 2/x))² > 2` if `x² > 2`.
Formalized here for real `x`.

Source: https://math.stackexchange.com/questions/228154
-/

namespace OMA.S_mse_228154

theorem main : ∀ x : ℝ, x ^ 2 > 2 → ((1 / 2) * (x + 2 / x)) ^ 2 > 2 := by
  sorry

end OMA.S_mse_228154

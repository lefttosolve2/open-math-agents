import Mathlib

/-!
# log(x + 1) − log(x) < 1/x for x > 0

The question asks to show that `log(x + 1) − log(x) < 1/x` for `x > 0`.
Formalized here with the natural logarithm on the reals.

Source: https://math.stackexchange.com/questions/2067473
-/

namespace OMA.S_mse_2067473

theorem main : ∀ x : ℝ, 0 < x → Real.log (x + 1) - Real.log x < 1 / x := by
  sorry

end OMA.S_mse_2067473

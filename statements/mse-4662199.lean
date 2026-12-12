import Mathlib

/-!
# |x − w| + |y − z| ≥ |x − z| + |y − w| when x ≤ y and z ≤ w

The question asks: let `x ≤ y` and `z ≤ w`; prove `|x − w| + |y − z| ≥ |x − z| + |y − w|`.
Formalized here for real numbers.

Source: https://math.stackexchange.com/questions/4662199
-/

namespace OMA.S_mse_4662199

theorem main : ∀ x y z w : ℝ, x ≤ y → z ≤ w → |x - w| + |y - z| ≥ |x - z| + |y - w| := by
  sorry

end OMA.S_mse_4662199

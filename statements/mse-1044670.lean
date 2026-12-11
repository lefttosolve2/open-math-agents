import Mathlib

/-!
# f(x) = x^4 is continuous at x = -7

The question asks to show that `f(x) = x^4` is continuous at `x = -7`.
Formalized here with `ContinuousAt`.

Source: https://math.stackexchange.com/questions/1044670
-/

namespace OMA.S_mse_1044670

theorem main : ContinuousAt (fun x : ℝ => x ^ 4) (-7) := by
  sorry

end OMA.S_mse_1044670

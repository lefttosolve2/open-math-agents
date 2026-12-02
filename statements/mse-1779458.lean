import Mathlib

/-!
# y = sqrt(x^2 + 1) - x is injective

The question asks whether `y = √(x^2+1) - x` is one-to-one.
Formalized here: `fun x => √(x^2+1) - x` is injective on `ℝ`.

Source: https://math.stackexchange.com/questions/1779458
-/

namespace OMA.S_mse_1779458

theorem main : Function.Injective (fun x : ℝ => Real.sqrt (x ^ 2 + 1) - x) := by
  sorry

end OMA.S_mse_1779458

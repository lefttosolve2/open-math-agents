import Mathlib

/-!
# x³ + 3x + 1 is injective

The question asks how to show algebraically that `x³ + 3x + 1` is injective.
Formalized here: `Function.Injective (fun x : ℝ => x ^ 3 + 3 * x + 1)`.

Source: https://math.stackexchange.com/questions/1305504
-/

namespace OMA.S_mse_1305504

theorem main : Function.Injective (fun x : ℝ => x ^ 3 + 3 * x + 1) := by
  sorry

end OMA.S_mse_1305504

import Mathlib

/-!
# Midpoint norm inequality in an inner product space

The question asks for a proof that `||(x+y)/2||^2 ≤ ||x||^2/2 + ||y||^2/2`.
Formalized here: for vectors `x, y` in a real inner product space, `||(1/2)(x+y)||^2 ≤ (1/2)||x||^2 + (1/2)||y||^2`.

Source: https://math.stackexchange.com/questions/2527318
-/

namespace OMA.S_mse_2527318

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E), ‖(1 / 2 : ℝ) • (x + y)‖ ^ 2 ≤ (1 / 2) * ‖x‖ ^ 2 + (1 / 2) * ‖y‖ ^ 2 := by
  sorry

end OMA.S_mse_2527318

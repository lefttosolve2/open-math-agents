import Mathlib

/-!
# ||x + y|| ||x - y|| ≤ ||x||^2 + ||y||^2

For vectors `x, y` in a real inner product space, `‖x + y‖ ‖x - y‖ ≤ ‖x‖² + ‖y‖²`.

Source: https://math.stackexchange.com/questions/2477145
-/

namespace OMA.S_mse_2477145

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E), ‖x + y‖ * ‖x - y‖ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  sorry

end OMA.S_mse_2477145

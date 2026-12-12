import Mathlib

/-!
# The zero vector has norm zero

The question asks to show that the zero vector has norm zero.
Formalized here: in a real inner product space, `‖(0 : E)‖ = 0`.

Source: https://math.stackexchange.com/questions/452412
-/

namespace OMA.S_mse_452412

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E], ‖(0 : E)‖ = 0 := by
  sorry

end OMA.S_mse_452412

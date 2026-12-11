import Mathlib

/-!
# arctan x + arctan(1/x) = π/2 for x > 0

The question asks to verify `arctan x + arctan(1/x) = π/2`.
Formalized here for real `x > 0`.

Source: https://math.stackexchange.com/questions/720517
-/

namespace OMA.S_mse_720517

theorem main : ∀ x : ℝ, 0 < x → Real.arctan x + Real.arctan (1 / x) = Real.pi / 2 := by
  sorry

end OMA.S_mse_720517

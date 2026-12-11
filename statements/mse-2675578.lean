import Mathlib

/-!
# A + B + C = π implies cos B = sin A sin C − cos A cos C

The question: if `A + B + C = 180°`, show `cos B = sin A sin C − cos A cos C`. Angles are in radians, so the hypothesis is `A + B + C = π`. Then `cos B = cos(π − (A + C)) = −cos(A + C) = sin A sin C − cos A cos C`.

Source: https://math.stackexchange.com/questions/2675578
-/

namespace OMA.S_mse_2675578

theorem main : ∀ A B C : ℝ, A + B + C = Real.pi → Real.cos B = Real.sin A * Real.sin C - Real.cos A * Real.cos C := by
  sorry

end OMA.S_mse_2675578

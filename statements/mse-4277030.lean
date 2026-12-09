import Mathlib

/-!
# If A + B + C = π, then cos A + cos B + cos C = 1 + 4 sin(A/2) sin(B/2) sin(C/2)

The question: prove the triangle identity `cos A + cos B + cos C = 1 + 4 sin(A/2) sin(B/2) sin(C/2)`. Stated for real `A, B, C` with `A + B + C = π`. With `a = A/2`, `b = B/2`: `cos C = −cos(2(a + b))` and `sin(C/2) = cos(a + b)`; both sides then agree using `sin² + cos² = 1`.

Source: https://math.stackexchange.com/questions/4277030
-/

namespace OMA.S_mse_4277030

theorem main : ∀ A B C : ℝ, A + B + C = Real.pi → Real.cos A + Real.cos B + Real.cos C = 1 + 4 * Real.sin (A / 2) * Real.sin (B / 2) * Real.sin (C / 2) := by
  sorry

end OMA.S_mse_4277030

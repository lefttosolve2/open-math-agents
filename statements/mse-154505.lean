import Mathlib

/-!
# sin 2A + sin 2B + sin 2C = 4 sin A sin B sin C when A + B + C = π

The question: prove that `sin(2A) + sin(2B) + sin(2C) = 4 sin(A) sin(B) sin(C)` when `A, B, C` are the angles of a triangle. Formalized for all reals with `A + B + C = π` (the identity only uses this).

Source: https://math.stackexchange.com/questions/154505
-/

namespace OMA.S_mse_154505

theorem main : ∀ A B C : ℝ, A + B + C = Real.pi → Real.sin (2 * A) + Real.sin (2 * B) + Real.sin (2 * C) = 4 * Real.sin A * Real.sin B * Real.sin C := by
  sorry

end OMA.S_mse_154505

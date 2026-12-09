import Mathlib

/-!
# In a triangle, sin²(A/2) + sin²(B/2) + sin²(C/2) + 2 sin(A/2) sin(B/2) sin(C/2) = 1

The question: for a triangle `ABC`, prove `sin²(A/2) + sin²(B/2) + sin²(C/2) + 2 sin(A/2) sin(B/2) sin(C/2) = 1`. Stated for all reals with `A + B + C = π` (positivity of the angles is not needed). `sin(C/2) = cos(A/2 + B/2)`; expanding the cosine, the identity reduces to `sin² + cos² = 1` for `A/2` and `B/2`.

Source: https://math.stackexchange.com/questions/1507437
-/

namespace OMA.S_mse_1507437

theorem main : ∀ A B C : ℝ, A + B + C = Real.pi → Real.sin (A / 2) ^ 2 + Real.sin (B / 2) ^ 2 + Real.sin (C / 2) ^ 2 + 2 * Real.sin (A / 2) * Real.sin (B / 2) * Real.sin (C / 2) = 1 := by
  sorry

end OMA.S_mse_1507437

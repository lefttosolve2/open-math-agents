import Mathlib

/-!
# (7 cos x − sin x)² = A cos 2x + B sin 2x + C with integers A, B, C

The question: show that `(7cos x − sin x)² = A cos(2x) + B sin(2x) + C` for all `x`, for some integers `A, B, C`. Take `A = 24`, `B = −7`, `C = 25`: expanding with `cos 2x = 2cos²x − 1` and `sin 2x = 2 sin x cos x`, the difference is `sin²x + cos²x − 1 = 0`.

Source: https://math.stackexchange.com/questions/906377
-/

namespace OMA.S_mse_906377

theorem main : ∃ A B C : ℤ, ∀ x : ℝ, (7 * Real.cos x - Real.sin x) ^ 2 = A * Real.cos (2 * x) + B * Real.sin (2 * x) + C := by
  sorry

end OMA.S_mse_906377

import Mathlib

/-!
# cos(3(x − π/4))/cos(x − π/4) = (sin 3x − cos 3x)/(sin x + cos x)

The question: show `cos(3(x − π/4))/cos(x − π/4) = (sin 3x − cos 3x)/(sin x + cos x)`. Both denominators are taken nonzero. With `cos(x − π/4) = (√2/2)(cos x + sin x)`, the left side is `4cos²(x − π/4) − 3 = 4 sin x cos x − 1`, and `sin 3x − cos 3x = (sin x + cos x)(4 sin x cos x − 1)`.

Source: https://math.stackexchange.com/questions/3834441
-/

namespace OMA.S_mse_3834441

theorem main : ∀ x : ℝ, Real.cos (x - Real.pi / 4) ≠ 0 → Real.sin x + Real.cos x ≠ 0 → Real.cos (3 * (x - Real.pi / 4)) / Real.cos (x - Real.pi / 4) = (Real.sin (3 * x) - Real.cos (3 * x)) / (Real.sin x + Real.cos x) := by
  sorry

end OMA.S_mse_3834441

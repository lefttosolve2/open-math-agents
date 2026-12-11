import Mathlib

/-!
# tan 3x = (sin x + sin 3x + sin 5x)/(cos x + cos 3x + cos 5x)

The question: show that `tan 3x = (sin x + sin 3x + sin 5x)/(cos x + cos 3x + cos 5x)`. Formalized for real `x` with nonzero denominator `cos x + cos 3x + cos 5x` (where the right side is defined). The proof writes numerator and denominator as `sin 3x (1 + 2 cos 2x)` and `cos 3x (1 + 2 cos 2x)`.

Source: https://math.stackexchange.com/questions/113451
-/

namespace OMA.S_mse_113451

theorem main : ∀ x : ℝ, Real.cos x + Real.cos (3 * x) + Real.cos (5 * x) ≠ 0 → Real.tan (3 * x) = (Real.sin x + Real.sin (3 * x) + Real.sin (5 * x)) / (Real.cos x + Real.cos (3 * x) + Real.cos (5 * x)) := by
  sorry

end OMA.S_mse_113451

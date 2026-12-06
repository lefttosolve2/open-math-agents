import Mathlib

/-!
# |cos y − cos x| < |x − y| for x ≠ y

The question: prove `|cos(y) − cos(x)| < |x − y|` for all real `x ≠ y`. Write `cos y − cos x = −2 sin((y + x)/2) sin((y − x)/2)`; then `|cos y − cos x| ≤ 2|sin((y − x)/2)| < 2|(y − x)/2| = |x − y|`, using `|sin t| < |t|` for `t ≠ 0`.

Source: https://math.stackexchange.com/questions/2258319
-/

namespace OMA.S_mse_2258319

theorem main : ∀ x y : ℝ, x ≠ y → |Real.cos y - Real.cos x| < |x - y| := by
  sorry

end OMA.S_mse_2258319

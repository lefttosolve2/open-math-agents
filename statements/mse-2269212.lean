import Mathlib

/-!
# 0 is the only zero of sin(2x) + 2x

The question: show that `0` is the only zero of `sin(2x) + 2x`. Formalized as `sin(2x) + 2x = 0 ↔ x = 0`. If `x ≠ 0`, then `|sin(2x)| < |2x|`, while `sin(2x) = −2x` would give equality.

Source: https://math.stackexchange.com/questions/2269212
-/

namespace OMA.S_mse_2269212

theorem main : ∀ x : ℝ, Real.sin (2 * x) + 2 * x = 0 ↔ x = 0 := by
  sorry

end OMA.S_mse_2269212

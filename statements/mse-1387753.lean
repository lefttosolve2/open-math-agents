import Mathlib

/-!
# (1 + sin α − cos α)/(1 + sin α + cos α) = tan(α/2)

The question: prove `(1 + sin α − cos α)/(1 + sin α + cos α) = tan(α/2)`. Stated for real `α` with the denominator nonzero (the identity is meaningless otherwise). With `t = α/2`, the denominator is `2 cos t (sin t + cos t)` and the numerator is `2 sin t (sin t + cos t)`; so `cos t ≠ 0` and cross-multiplying reduces to `sin² t + cos² t = 1`.

Source: https://math.stackexchange.com/questions/1387753
-/

namespace OMA.S_mse_1387753

theorem main : ∀ α : ℝ, 1 + Real.sin α + Real.cos α ≠ 0 → (1 + Real.sin α - Real.cos α) / (1 + Real.sin α + Real.cos α) = Real.tan (α / 2) := by
  sorry

end OMA.S_mse_1387753

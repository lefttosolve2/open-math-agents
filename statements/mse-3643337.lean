import Mathlib

/-!
# arcsin|sin x| − arccos|cos x| = 0 for all real x

The question: show `arcsin|sin x| − arccos|cos x| = 0` for every real `x`. For `0 ≤ c ≤ 1`, `arccos c = arcsin √(1 − c²)`, and `√(1 − cos²x) = √(sin²x) = |sin x|`.

Source: https://math.stackexchange.com/questions/3643337
-/

namespace OMA.S_mse_3643337

theorem main : ∀ x : ℝ, Real.arcsin |Real.sin x| - Real.arccos |Real.cos x| = 0 := by
  sorry

end OMA.S_mse_3643337

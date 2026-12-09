import Mathlib

/-!
# 1 + |x| ≤ (1 + |y|)(1 + |x − y|)

The question asks how to prove the inequality `1 + |x| ≤ (1 + |y|)(1 + |x − y|)`.
Formalized here for real `x`, `y`.

Source: https://math.stackexchange.com/questions/3093232
-/

namespace OMA.S_mse_3093232

theorem main : ∀ x y : ℝ, 1 + |x| ≤ (1 + |y|) * (1 + |x - y|) := by
  sorry

end OMA.S_mse_3093232

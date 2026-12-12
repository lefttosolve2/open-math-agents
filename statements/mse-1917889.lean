import Mathlib

/-!
# |x+y|/(1+|x+y|) <= |x|/(1+|x|) + |y|/(1+|y|)

The question asks to prove `|x+y|/(1+|x+y|) ≤ |x|/(1+|x|) + |y|/(1+|y|)`.
Formalized here for all real `x, y`.

Source: https://math.stackexchange.com/questions/1917889
-/

namespace OMA.S_mse_1917889

theorem main : ∀ x y : ℝ, |x + y| / (1 + |x + y|) ≤ |x| / (1 + |x|) + |y| / (1 + |y|) := by
  sorry

end OMA.S_mse_1917889

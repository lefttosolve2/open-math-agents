import Mathlib

/-!
# (|x| + |y|)^p ≤ |x|^p + |y|^p for 0 < p ≤ 1

The question asks for a proof of `(|x| + |y|)^p ≤ |x|^p + |y|^p` for real `x, y` and `p ∈ (0, 1]`.
Formalized here: the inequality with real powers.

Source: https://math.stackexchange.com/questions/1016534
-/

namespace OMA.S_mse_1016534

theorem main : ∀ x y p : ℝ, 0 < p → p ≤ 1 → (|x| + |y|) ^ p ≤ |x| ^ p + |y| ^ p := by
  sorry

end OMA.S_mse_1016534

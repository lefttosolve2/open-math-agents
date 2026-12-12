import Mathlib

/-!
# Is |a^p - b^p| <= |a - b|^p for a, b > 0, p >= 1?

The question asks whether, for real `a, b > 0` and `p ≥ 1`, the inequality `|a^p - b^p| ≤ |a - b|^p` holds.
Formalized here: the statement that it holds for all such `a, b, p` (real powers) is false.

Source: https://math.stackexchange.com/questions/2972714
-/

namespace OMA.S_mse_2972714

theorem main : ¬ (∀ a b p : ℝ, 0 < a → 0 < b → 1 ≤ p → |a ^ p - b ^ p| ≤ |a - b| ^ p) := by
  sorry

end OMA.S_mse_2972714

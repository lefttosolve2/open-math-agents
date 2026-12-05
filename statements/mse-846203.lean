import Mathlib

/-!
# If α is a root of 4x² + 2x − 1 = 0, the other root is 4α³ − 3α

The question: if `α` is a root of `4x² + 2x − 1 = 0`, prove that the other root is `4α³ − 3α`. Formalized as: `4α³ − 3α = −1/2 − α` (the other root, since the roots sum to `−1/2`), and `4α³ − 3α` is itself a root.

Source: https://math.stackexchange.com/questions/846203
-/

namespace OMA.S_mse_846203

theorem main : ∀ α : ℝ, 4 * α ^ 2 + 2 * α - 1 = 0 → 4 * α ^ 3 - 3 * α = -1 / 2 - α ∧ 4 * (4 * α ^ 3 - 3 * α) ^ 2 + 2 * (4 * α ^ 3 - 3 * α) - 1 = 0 := by
  sorry

end OMA.S_mse_846203

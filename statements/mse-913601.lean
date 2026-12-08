import Mathlib

/-!
# The solutions of |||||x| − 1| − 1| − 1| − 1| = 0 are 0, ±2, ±4

The question: find all real solutions of `|||||x| − 1| − 1| − 1| − 1| = 0`. Stated: for real `x` the equation holds exactly when `x ∈ {0, 2, −2, 4, −4}`. Peeling one absolute value at a time: the inner expression is `1`, then `0` or `2`, then `1` or `3` (the negative options are impossible), then `|x| ∈ {0, 2, 4}`.

Source: https://math.stackexchange.com/questions/913601
-/

namespace OMA.S_mse_913601

theorem main : ∀ x : ℝ, |(|(|(|(|x| - 1)| - 1)| - 1)| - 1)| = 0 ↔ x = 0 ∨ x = 2 ∨ x = -2 ∨ x = 4 ∨ x = -4 := by
  sorry

end OMA.S_mse_913601

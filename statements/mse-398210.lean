import Mathlib

/-!
# No number of the form 8k + 3 or 8k + 7 is a² + 5b²

The question: show that no number of the form `8k + 3` or `8k + 7` can be written in the form `a² + 5b²` (for integers `a, b, k`).

Source: https://math.stackexchange.com/questions/398210
-/

namespace OMA.S_mse_398210

theorem main : ∀ k a b : ℤ, a ^ 2 + 5 * b ^ 2 ≠ 8 * k + 3 ∧ a ^ 2 + 5 * b ^ 2 ≠ 8 * k + 7 := by
  sorry

end OMA.S_mse_398210

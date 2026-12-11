import Mathlib

/-!
# The real solutions of x|x| - 6x + 7 = 0 are -7 and 3 ± √2

The question: solve `x|x| - 6x + 7 = 0`; the book says `1` is not a solution. Answer: the real solutions are exactly `-7`, `3 + √2` and `3 - √2`.

Source: https://math.stackexchange.com/questions/2284036
-/

namespace OMA.S_mse_2284036

theorem main : ∀ x : ℝ, x * |x| - 6 * x + 7 = 0 ↔ x = -7 ∨ x = 3 + Real.sqrt 2 ∨ x = 3 - Real.sqrt 2 := by
  sorry

end OMA.S_mse_2284036

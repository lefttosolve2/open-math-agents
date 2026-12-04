import Mathlib

/-!
# The sum of squares of four consecutive natural numbers is never a square

The question asks to show that the sum of the squares of four consecutive natural numbers is never a perfect square.

Source: https://math.stackexchange.com/questions/520093
-/

namespace OMA.S_mse_520093

theorem main : ∀ n : ℕ, ¬ IsSquare (n ^ 2 + (n + 1) ^ 2 + (n + 2) ^ 2 + (n + 3) ^ 2) := by
  sorry

end OMA.S_mse_520093

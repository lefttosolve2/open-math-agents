import Mathlib

/-!
# x² − y² = a, 2xy = b always has a real solution

The question: show that the system `x² − y² = a`, `2xy = b` has a solution `(x, y) ∈ ℝ²` for all real `a`, `b` (the post suspects it is false). Take a complex `z` with `z² = a + bi`; then `x = Re z`, `y = Im z` work.

Source: https://math.stackexchange.com/questions/3022475
-/

namespace OMA.S_mse_3022475

theorem main : ∀ a b : ℝ, ∃ x y : ℝ, x ^ 2 - y ^ 2 = a ∧ 2 * x * y = b := by
  sorry

end OMA.S_mse_3022475

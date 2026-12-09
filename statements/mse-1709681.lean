import Mathlib

/-!
# e^x ≤ 1/(1 − x) for x < 1

The question asks to prove that `e^x ≤ 1/(1 − x)` for `x < 1`.

Source: https://math.stackexchange.com/questions/1709681
-/

namespace OMA.S_mse_1709681

theorem main : ∀ x : ℝ, x < 1 → Real.exp x ≤ 1 / (1 - x) := by
  sorry

end OMA.S_mse_1709681

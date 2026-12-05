import Mathlib

/-!
# y ≥ 0 and y(y+1) ≤ (x+1)² imply y(y-1) ≤ x²

The question: if `x` and `y` are real numbers with `y ≥ 0` and `y(y+1) ≤ (x+1)²`, does `y(y-1) ≤ x²` follow? Answer: yes.

Source: https://math.stackexchange.com/questions/363169
-/

namespace OMA.S_mse_363169

theorem main : ∀ x y : ℝ, 0 ≤ y → y * (y + 1) ≤ (x + 1) ^ 2 → y * (y - 1) ≤ x ^ 2 := by
  sorry

end OMA.S_mse_363169

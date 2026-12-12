import Mathlib

/-!
# 1/(x+1)^2 + 1/(y+1)^2 ≥ 1/(xy+1)

The question asks to prove that for all `x, y > 0`, `1/(x+1)^2 + 1/(y+1)^2 ≥ 1/(xy+1)`.

Source: https://math.stackexchange.com/questions/2902350
-/

namespace OMA.S_mse_2902350

theorem main : ∀ x y : ℝ, 0 < x → 0 < y → 1 / (x + 1) ^ 2 + 1 / (y + 1) ^ 2 ≥ 1 / (x * y + 1) := by
  sorry

end OMA.S_mse_2902350

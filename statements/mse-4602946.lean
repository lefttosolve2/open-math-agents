import Mathlib

/-!
# 1 + x³ + y³ ≥ x + x²y + y² for x, y ≥ 0

The question asks how to prove without calculus that for all `x, y ≥ 0`, `1 + x³ + y³ ≥ x + x²y + y²`.

Source: https://math.stackexchange.com/questions/4602946
-/

namespace OMA.S_mse_4602946

theorem main : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 1 + x ^ 3 + y ^ 3 ≥ x + x ^ 2 * y + y ^ 2 := by
  sorry

end OMA.S_mse_4602946

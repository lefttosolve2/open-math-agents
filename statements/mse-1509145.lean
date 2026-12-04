import Mathlib

/-!
# |(x + yz)/(x^2 + y^2)| ≤ 1 when x^2 + y^2 - z^2 = 1

The question asks to prove: if `x, y, z` are real with `x^2 + y^2 - z^2 = 1`, then `|(x + yz)/(x^2 + y^2)| ≤ 1`.

Source: https://math.stackexchange.com/questions/1509145
-/

namespace OMA.S_mse_1509145

theorem main : ∀ x y z : ℝ, x ^ 2 + y ^ 2 - z ^ 2 = 1 → |(x + y * z) / (x ^ 2 + y ^ 2)| ≤ 1 := by
  sorry

end OMA.S_mse_1509145

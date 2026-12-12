import Mathlib

/-!
# ab + bc + cd ≤ 1/4 when a + b + c + d = 1

The question asks: if `a, b, c, d` are nonnegative reals with `a + b + c + d = 1`, prove `ab + bc + cd ≤ 1/4`.

Source: https://math.stackexchange.com/questions/1958773
-/

namespace OMA.S_mse_1958773

theorem main : ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → a + b + c + d = 1 → a * b + b * c + c * d ≤ 1 / 4 := by
  sorry

end OMA.S_mse_1958773

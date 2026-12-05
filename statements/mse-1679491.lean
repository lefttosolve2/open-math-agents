import Mathlib

/-!
# Minimum of x/(1+y²) + y/(1+x²) for x, y ≥ 0, x + y = 2 is 1

The question asks for the minimum of `x/(1+y²) + y/(1+x²)` over `x, y ≥ 0` with `x + y = 2`. Answer: `1`, attained at `x = y = 1`.

Source: https://math.stackexchange.com/questions/1679491
-/

namespace OMA.S_mse_1679491

theorem main : IsLeast {t : ℝ | ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x + y = 2 ∧ t = x / (1 + y ^ 2) + y / (1 + x ^ 2)} 1 := by
  sorry

end OMA.S_mse_1679491

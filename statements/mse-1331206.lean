import Mathlib

/-!
# If a² + b² = c² with c ≥ 0, then a + b ≤ c√2

The question: if `a² + b² = c²` (as for the sides of a right triangle), show `a + b ≤ c√2`. Stated for reals with `c ≥ 0` (a side length). Since `(a + b)² ≤ 2(a² + b²) = 2c² = (c√2)²` and `c√2 ≥ 0`.

Source: https://math.stackexchange.com/questions/1331206
-/

namespace OMA.S_mse_1331206

theorem main : ∀ a b c : ℝ, 0 ≤ c → a ^ 2 + b ^ 2 = c ^ 2 → a + b ≤ c * Real.sqrt 2 := by
  sorry

end OMA.S_mse_1331206

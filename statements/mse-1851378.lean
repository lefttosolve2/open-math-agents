import Mathlib

/-!
# x/√y + y/√x ≥ √x + √y for x, y > 0

The question: prove `x/√y + y/√x ≥ √x + √y` for all positive `x, y`. With `a = √x`, `b = √y`, it reads `a²/b + b²/a ≥ a + b`, i.e. `a³ + b³ − ab(a + b) = (a + b)(a − b)² ≥ 0`.

Source: https://math.stackexchange.com/questions/1851378
-/

namespace OMA.S_mse_1851378

theorem main : ∀ x y : ℝ, 0 < x → 0 < y → Real.sqrt x + Real.sqrt y ≤ x / Real.sqrt y + y / Real.sqrt x := by
  sorry

end OMA.S_mse_1851378

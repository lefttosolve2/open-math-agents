import Mathlib

/-!
# 1/x+1/y+1/z = 4 gives Σ 1/(2x+y+z) ≤ 1

The question asks: given `x, y, z > 0` with `1/x + 1/y + 1/z = 4`, prove `1/(2x+y+z) + 1/(x+2y+z) + 1/(x+y+2z) ≤ 1`.
Formalized here for real `x, y, z`.

Source: https://math.stackexchange.com/questions/517323
-/

namespace OMA.S_mse_517323

theorem main : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → 1 / x + 1 / y + 1 / z = 4 → 1 / (2 * x + y + z) + 1 / (x + 2 * y + z) + 1 / (x + y + 2 * z) ≤ 1 := by
  sorry

end OMA.S_mse_517323

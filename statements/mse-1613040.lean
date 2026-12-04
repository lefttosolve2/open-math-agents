import Mathlib

/-!
# √(x+y+z) >= √(x-1) + √(z-1) when x, y, z > 1 and 1/x + 1/y + 1/z = 2

The question asks to prove that for reals `x, y, z > 1` with `1/x + 1/y + 1/z = 2`, `√(x+y+z) ≥ √(x-1) + √(z-1)`.
Formalized here exactly so.

Source: https://math.stackexchange.com/questions/1613040
-/

namespace OMA.S_mse_1613040

theorem main : ∀ x y z : ℝ, 1 < x → 1 < y → 1 < z → 1 / x + 1 / y + 1 / z = 2 → Real.sqrt (x - 1) + Real.sqrt (z - 1) ≤ Real.sqrt (x + y + z) := by
  sorry

end OMA.S_mse_1613040

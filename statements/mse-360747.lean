import Mathlib

/-!
# tan 75° = 2 + √3

The question: prove that `tan(75°) = 2 + √3`. In radians `75° = 5π/12 = π/4 + π/6`; the proof uses the addition formulas and the exact values at `π/4` and `π/6`.

Source: https://math.stackexchange.com/questions/360747
-/

namespace OMA.S_mse_360747

theorem main : Real.tan (5 * Real.pi / 12) = 2 + Real.sqrt 3 := by
  sorry

end OMA.S_mse_360747

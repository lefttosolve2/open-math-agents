import Mathlib

/-!
# Simplify 1 / (sqrt(4+2√3) - sqrt(4-2√3))

The question asks to simplify `1 / (√(4+2√3) - √(4-2√3))`.
Formalized here as the equation with value `1/2`.

Source: https://math.stackexchange.com/questions/1790343
-/

namespace OMA.S_mse_1790343

theorem main : 1 / (Real.sqrt (4 + 2 * Real.sqrt 3) - Real.sqrt (4 - 2 * Real.sqrt 3)) = 1 / 2 := by
  sorry

end OMA.S_mse_1790343

import Mathlib

/-!
# π > 24 √(2 - √(2 + √(2 + √3)))

The question asks to prove `π > 24 √(2 - √(2 + √(2 + √3)))`.
Formalized here exactly so, over `ℝ`.

Source: https://math.stackexchange.com/questions/952872
-/

namespace OMA.S_mse_952872

theorem main : 24 * Real.sqrt (2 - Real.sqrt (2 + Real.sqrt (2 + Real.sqrt 3))) < Real.pi := by
  sorry

end OMA.S_mse_952872

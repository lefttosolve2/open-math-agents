import Mathlib

/-!
# Evaluate sqrt(6 - 2 sqrt 5) + sqrt(6 + 2 sqrt 5)

The question asks for the value of `√(6 − 2√5) + √(6 + 2√5)`.
Formalized here: the sum equals `2 * √5`.

Source: https://math.stackexchange.com/questions/1871377
-/

namespace OMA.S_mse_1871377

theorem main : Real.sqrt (6 - 2 * Real.sqrt 5) + Real.sqrt (6 + 2 * Real.sqrt 5) = 2 * Real.sqrt 5 := by
  sorry

end OMA.S_mse_1871377

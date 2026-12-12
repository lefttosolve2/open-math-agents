import Mathlib

/-!
# Simplify (2 + sqrt 3) / (6 + 4 sqrt 3)

The question asks how to show that `(2 + √3)/(6 + 4√3) = 1/(2√3)`.
Formalized here: the equality in the reals.

Source: https://math.stackexchange.com/questions/3404897
-/

namespace OMA.S_mse_3404897

theorem main : (2 + Real.sqrt 3) / (6 + 4 * Real.sqrt 3) = 1 / (2 * Real.sqrt 3) := by
  sorry

end OMA.S_mse_3404897

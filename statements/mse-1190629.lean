import Mathlib

/-!
# Rationalize 1 / (1 + sqrt 3 + sqrt 5 + sqrt 15)

The question asks how to write `1/(1 + √3 + √5 + √15)` with a rational denominator (hint: factor the denominator as `(1+√3)(1+√5)`).
Formalized here: `1/(1 + √3 + √5 + √15) = (√3 - 1)(√5 - 1)/8`.

Source: https://math.stackexchange.com/questions/1190629
-/

namespace OMA.S_mse_1190629

theorem main : (1 : ℝ) / (1 + Real.sqrt 3 + Real.sqrt 5 + Real.sqrt 15) = (Real.sqrt 3 - 1) * (Real.sqrt 5 - 1) / 8 := by
  sorry

end OMA.S_mse_1190629

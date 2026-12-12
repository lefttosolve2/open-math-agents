import Mathlib

/-!
# 2√6/(√2 + √3 + √5) = √2 + √3 − √5

The question: rationalise `2√6/(√2 + √3 + √5)`. Stated as the closed form `√2 + √3 − √5`, as an equality of real numbers. Here `(√2 + √3 − √5)(√2 + √3 + √5) = (√2 + √3)² − 5 = 2√6`.

Source: https://math.stackexchange.com/questions/720867
-/

namespace OMA.S_mse_720867

theorem main : 2 * Real.sqrt 6 / (Real.sqrt 2 + Real.sqrt 3 + Real.sqrt 5) = Real.sqrt 2 + Real.sqrt 3 - Real.sqrt 5 := by
  sorry

end OMA.S_mse_720867

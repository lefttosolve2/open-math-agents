import Mathlib

/-!
# 1/(2√2 + √3) = (2√2 − √3)/5

The question: show `1/(2√2 + √3) = (2√2 − √3)/5`. Cross-multiplying, `(2√2 − √3)(2√2 + √3) = 8 − 3 = 5`.

Source: https://math.stackexchange.com/questions/1618339
-/

namespace OMA.S_mse_1618339

theorem main : 1 / (2 * Real.sqrt 2 + Real.sqrt 3) = (2 * Real.sqrt 2 - Real.sqrt 3) / 5 := by
  sorry

end OMA.S_mse_1618339

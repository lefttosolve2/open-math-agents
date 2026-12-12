import Mathlib

/-!
# 2√(2 + √3) = √2 + √6

The question: prove `2√(2 + √3) = √2 + √6`. Both sides are nonnegative and both squares equal `8 + 4√3`, using `√6 = √2·√3`.

Source: https://math.stackexchange.com/questions/1586764
-/

namespace OMA.S_mse_1586764

theorem main : 2 * Real.sqrt (2 + Real.sqrt 3) = Real.sqrt 2 + Real.sqrt 6 := by
  sorry

end OMA.S_mse_1586764

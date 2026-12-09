import Mathlib

/-!
# 1/(1 + √2 + √3) + 1/(1 − √2 + √3) + 1/(1 + √2 − √3) + 1/(1 − √2 − √3) = 2

The question: evaluate `1/(1 + √2 + √3) + 1/(1 − √2 + √3) + 1/(1 + √2 − √3) + 1/(1 − √2 − √3)`. The value is `2`: the first two terms add to `2(1 + √3)/((1 + √3)² − 2) = 1`, and the last two to `2(1 − √3)/((1 − √3)² − 2) = 1`.

Source: https://math.stackexchange.com/questions/1375531
-/

namespace OMA.S_mse_1375531

theorem main : 1 / (1 + Real.sqrt 2 + Real.sqrt 3) + 1 / (1 - Real.sqrt 2 + Real.sqrt 3) + 1 / (1 + Real.sqrt 2 - Real.sqrt 3) + 1 / (1 - Real.sqrt 2 - Real.sqrt 3) = 2 := by
  sorry

end OMA.S_mse_1375531

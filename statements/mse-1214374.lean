import Mathlib

/-!
# 1/log_2 π + 1/log_π 2 > 2

The question asks for a proof that `1/log_2 π + 1/log_π 2 > 2`.
Formalized here: with `Real.logb`.

Source: https://math.stackexchange.com/questions/1214374
-/

namespace OMA.S_mse_1214374

theorem main : 1 / Real.logb 2 Real.pi + 1 / Real.logb Real.pi 2 > 2 := by
  sorry

end OMA.S_mse_1214374

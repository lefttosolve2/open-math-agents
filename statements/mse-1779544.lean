import Mathlib

/-!
# 1/log_2(pi) + 1/log_3(pi) + 1/log_5(pi) < 3

The question asks to prove `1/log_2(π) + 1/log_3(π) + 1/log_5(π) < 3`.
Formalized here with Mathlib `Real.logb`.

Source: https://math.stackexchange.com/questions/1779544
-/

namespace OMA.S_mse_1779544

theorem main : 1 / Real.logb 2 Real.pi + 1 / Real.logb 3 Real.pi + 1 / Real.logb 5 Real.pi < 3 := by
  sorry

end OMA.S_mse_1779544

import Mathlib

/-!
# log_2 3 < log_3 6

The question asks to prove `log_2 3 < log_3 6`.
Formalized here with `Real.logb`.

Source: https://math.stackexchange.com/questions/1994320
-/

namespace OMA.S_mse_1994320

theorem main : Real.logb 2 3 < Real.logb 3 6 := by
  sorry

end OMA.S_mse_1994320

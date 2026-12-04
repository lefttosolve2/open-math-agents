import Mathlib

/-!
# (√5 + 1)/2 > log₂ 3

The question asks to prove `(√5 + 1)/2 > log₂ 3`.
Formalized here with `Real.logb 2 3`.

Source: https://math.stackexchange.com/questions/4714376
-/

namespace OMA.S_mse_4714376

theorem main : (Real.sqrt 5 + 1) / 2 > Real.logb 2 3 := by
  sorry

end OMA.S_mse_4714376

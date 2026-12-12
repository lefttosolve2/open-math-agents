import Mathlib

/-!
# e/π < √3/2

The question asks to prove that `e/π < √3/2` (without a calculator).
Formalized here over the reals with `Real.exp 1` and `Real.pi`.

Source: https://math.stackexchange.com/questions/2440310
-/

namespace OMA.S_mse_2440310

theorem main : Real.exp 1 / Real.pi < Real.sqrt 3 / 2 := by
  sorry

end OMA.S_mse_2440310

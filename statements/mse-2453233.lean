import Mathlib

/-!
# ((1 + √5)/2)^5 > 10

The question asks to show that `((1 + √5)/2)^5 > 10`. The proof uses `((1 + √5)/2)^5 = (11 + 5√5)/2` and `√5 > 9/5`.

Source: https://math.stackexchange.com/questions/2453233
-/

namespace OMA.S_mse_2453233

theorem main : ((1 + Real.sqrt 5) / 2) ^ 5 > 10 := by
  sorry

end OMA.S_mse_2453233

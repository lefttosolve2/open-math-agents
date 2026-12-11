import Mathlib

/-!
# x + 3^x < 4 exactly when x < 1

The question: solve `x + 3^x < 4` over the reals algebraically. Answer: the solution set is `x < 1`.

Source: https://math.stackexchange.com/questions/254953
-/

namespace OMA.S_mse_254953

theorem main : {x : ℝ | x + (3 : ℝ) ^ x < 4} = Set.Iio 1 := by
  sorry

end OMA.S_mse_254953

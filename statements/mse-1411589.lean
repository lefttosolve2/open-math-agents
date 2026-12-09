import Mathlib

/-!
# cos(arctan(1/2)) = 2/√5

The question: prove `cos(arctan(1/2)) = 2/√5`. `cos(arctan x) = 1/√(1 + x²)`, and `1 + 1/4 = 5/4` with `√(5/4) = √5/2`.

Source: https://math.stackexchange.com/questions/1411589
-/

namespace OMA.S_mse_1411589

theorem main : Real.cos (Real.arctan (1 / 2)) = 2 / Real.sqrt 5 := by
  sorry

end OMA.S_mse_1411589

import Mathlib

/-!
# 4^(1/log₄(3/4)) / 3^(1/log₃(3/4)) = 1/12

The question: prove that `4^(1/log₄(3/4)) / 3^(1/log₃(3/4)) = 1/12`. Powers are real powers and `logₐ` is `Real.logb a`.

Source: https://math.stackexchange.com/questions/161685
-/

namespace OMA.S_mse_161685

theorem main : (4 : ℝ) ^ (1 / Real.logb 4 (3 / 4)) / (3 : ℝ) ^ (1 / Real.logb 3 (3 / 4)) = 1 / 12 := by
  sorry

end OMA.S_mse_161685

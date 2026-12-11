import Mathlib

/-!
# 2^√7 > 5

The question: prove `2^√7 > 5`. `√7 > 5/2` since `7 > 25/4`, so `2^√7 > 2^{5/2}`, and `(2^{5/2})² = 32 > 25` gives `2^{5/2} > 5`.

Source: https://math.stackexchange.com/questions/1562588
-/

namespace OMA.S_mse_1562588

theorem main : (5 : ℝ) < (2 : ℝ) ^ Real.sqrt 7 := by
  sorry

end OMA.S_mse_1562588

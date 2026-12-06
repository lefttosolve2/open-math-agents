import Mathlib

/-!
# [2, 4) is not compact

The question: prove that `[2, 4)` is not compact. A compact subset of `ℝ` is closed, but `4` lies in the closure `[2, 4]` of `[2, 4)` and not in `[2, 4)`.

Source: https://math.stackexchange.com/questions/1972931
-/

namespace OMA.S_mse_1972931

theorem main : ¬ IsCompact (Set.Ico (2 : ℝ) 4) := by
  sorry

end OMA.S_mse_1972931

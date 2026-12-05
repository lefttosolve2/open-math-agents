import Mathlib

/-!
# Number of positive integers not satisfying log_2(4^x - 2*2^x + 17) > 5

The question asks for the number of positive integers `x` that do not satisfy `log₂(4ˣ - 2·2ˣ + 17) > 5`.
Formalized here: that set of positive integers has exactly `2` elements (it is `{1, 2}`).

Source: https://math.stackexchange.com/questions/1862237
-/

namespace OMA.S_mse_1862237

theorem main : {x : ℕ | 0 < x ∧ ¬ 5 < Real.logb 2 ((4 : ℝ) ^ x - 2 * 2 ^ x + 17)}.ncard = 2 := by
  sorry

end OMA.S_mse_1862237

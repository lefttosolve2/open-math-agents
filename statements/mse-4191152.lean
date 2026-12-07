import Mathlib

/-!
# x² − y² = 10 has no integer solution

The question: prove that `x² − y² = 10` has no integer solution. By the parities of `x` and `y`, `x² − y²` is `4t`, `4t + 1` or `4t − 1`, and `10` is none of these.

Source: https://math.stackexchange.com/questions/4191152
-/

namespace OMA.S_mse_4191152

theorem main : ¬ ∃ x y : ℤ, x ^ 2 - y ^ 2 = 10 := by
  sorry

end OMA.S_mse_4191152

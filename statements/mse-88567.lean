import Mathlib

/-!
# x^10000 + x^100 − 1 = 0 has a solution with 0 < x < 1

The question: prove that the equation `x^10000 + x^100 − 1 = 0` has a solution with `0 < x < 1`. The proof is the intermediate value theorem: the left side is `−1` at `0` and `1` at `1`.

Source: https://math.stackexchange.com/questions/88567
-/

namespace OMA.S_mse_88567

theorem main : ∃ x : ℝ, 0 < x ∧ x < 1 ∧ x ^ 10000 + x ^ 100 - 1 = 0 := by
  sorry

end OMA.S_mse_88567

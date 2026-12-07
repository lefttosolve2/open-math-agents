import Mathlib

/-!
# sup {(4 + x)/x : x ≥ 1} = 5 and inf {(4 + x)/x : x ≥ 1} = 1

The question: find and prove the least upper bound and greatest lower bound of `A = {(4 + x)/x : x ≥ 1}`. `(4 + x)/x = 1 + 4/x` is `5` at `x = 1` and at most `5`; it is always above `1`, and for `w > 1` the value at `x = 8/(w − 1) + 1` is below `w`.

Source: https://math.stackexchange.com/questions/3393439
-/

namespace OMA.S_mse_3393439

theorem main : sSup {y : ℝ | ∃ x : ℝ, 1 ≤ x ∧ y = (4 + x) / x} = 5 ∧ sInf {y : ℝ | ∃ x : ℝ, 1 ≤ x ∧ y = (4 + x) / x} = 1 := by
  sorry

end OMA.S_mse_3393439

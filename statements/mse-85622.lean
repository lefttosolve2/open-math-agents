import Mathlib

/-!
# sup {x sin x/(x + 1) : x > 0} = 1

The question: prove that `sup {x sin x/(x + 1) : x > 0} = 1`. Every value is at most `x/(x + 1) < 1`; at `x = π/2 + 2πN` the value is `x/(x + 1)`, which exceeds any `w < 1` once `N(1 − w) > w`.

Source: https://math.stackexchange.com/questions/85622
-/

namespace OMA.S_mse_85622

theorem main : sSup {y : ℝ | ∃ x : ℝ, 0 < x ∧ y = x * Real.sin x / (x + 1)} = 1 := by
  sorry

end OMA.S_mse_85622

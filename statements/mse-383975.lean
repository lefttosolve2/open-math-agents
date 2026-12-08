import Mathlib

/-!
# √(4 + 2√3) + √(4 − 2√3) = 2√3

The question: simplify `√(4 + 2√3) + √(4 − 2√3)`; WolframAlpha gives `2√3`. Stated as that equality of real numbers. Here `4 + 2√3 = (1 + √3)²` and `4 − 2√3 = (√3 − 1)²` with `√3 ≥ 1`.

Source: https://math.stackexchange.com/questions/383975
-/

namespace OMA.S_mse_383975

theorem main : Real.sqrt (4 + 2 * Real.sqrt 3) + Real.sqrt (4 - 2 * Real.sqrt 3) = 2 * Real.sqrt 3 := by
  sorry

end OMA.S_mse_383975

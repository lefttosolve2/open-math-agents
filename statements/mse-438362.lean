import Mathlib

/-!
# cos 18° = √(10 + 2√5)/4

The question: prove `cos 18° = (1/4)√(10 + 2√5)` without a calculator. Here `18° = π/10`. With `cos(π/5) = (1 + √5)/4`, `cos²(π/10) = (1 + cos(π/5))/2 = (5 + √5)/8 = ((1/4)√(10 + 2√5))²`, and both sides are positive.

Source: https://math.stackexchange.com/questions/438362
-/

namespace OMA.S_mse_438362

theorem main : Real.cos (Real.pi / 10) = Real.sqrt (10 + 2 * Real.sqrt 5) / 4 := by
  sorry

end OMA.S_mse_438362

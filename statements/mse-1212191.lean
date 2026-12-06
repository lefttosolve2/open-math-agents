import Mathlib

/-!
# 1/√x is continuous on (0, ∞)

The question: prove that `1/√x` is continuous on `(0, ∞)`. The square root is continuous, a constant is continuous, and `√x > 0` for `x > 0`, so the quotient is continuous there.

Source: https://math.stackexchange.com/questions/1212191
-/

namespace OMA.S_mse_1212191

theorem main : ContinuousOn (fun x : ℝ => 1 / Real.sqrt x) (Set.Ioi 0) := by
  sorry

end OMA.S_mse_1212191

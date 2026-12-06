import Mathlib

/-!
# 1/√(ax² + b) is uniformly continuous on ℝ for a, b > 0

The question: prove `f(x) = 1/√(ax² + b)` is uniformly continuous on `ℝ` for `a, b > 0`. `f` is continuous and tends to `0` as `|x| → ∞` (along the cocompact filter), and a continuous function with a limit at infinity is uniformly continuous.

Source: https://math.stackexchange.com/questions/2321303
-/

namespace OMA.S_mse_2321303

theorem main : ∀ a b : ℝ, 0 < a → 0 < b → UniformContinuous (fun x : ℝ => 1 / Real.sqrt (a * x ^ 2 + b)) := by
  sorry

end OMA.S_mse_2321303

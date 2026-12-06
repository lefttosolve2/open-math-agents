import Mathlib

/-!
# For positive reals a and b, √(a+b) ≠ √a + √b

The question: prove that for all positive reals `a` and `b`, `√(a+b) ≠ √a + √b`. Squaring an equality would give `2√a√b = 0`, while `√a√b > 0`.

Source: https://math.stackexchange.com/questions/2459873
-/

namespace OMA.S_mse_2459873

theorem main : ∀ a b : ℝ, 0 < a → 0 < b → Real.sqrt (a + b) ≠ Real.sqrt a + Real.sqrt b := by
  sorry

end OMA.S_mse_2459873

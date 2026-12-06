import Mathlib

/-!
# a^{log_b c} = c^{log_b a}

The question: prove `a^{log_b c} = c^{log_b a}`. Stated for real `a, c > 0` and a base `b > 0` with `b ≠ 1`, using the real power and `Real.logb`. Both sides equal `exp(log a · log c / log b)`.

Source: https://math.stackexchange.com/questions/2605624
-/

namespace OMA.S_mse_2605624

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → b ≠ 1 → 0 < c → a ^ Real.logb b c = c ^ Real.logb b a := by
  sorry

end OMA.S_mse_2605624

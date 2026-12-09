import Mathlib

/-!
# 3ˣ − 2ˣ > 1.5ˣ for x ≥ 2

The question asks to prove `3ˣ − 2ˣ > (1.5)ˣ` for all `x ≥ 2`.
Formalized here for real `x` with real powers.

Source: https://math.stackexchange.com/questions/4667132
-/

namespace OMA.S_mse_4667132

theorem main : ∀ x : ℝ, 2 ≤ x → (3 : ℝ) ^ x - 2 ^ x > (1.5 : ℝ) ^ x := by
  sorry

end OMA.S_mse_4667132

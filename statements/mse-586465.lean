import Mathlib

/-!
# aᵃbᵇ + aᵇbᵃ ≤ 1 when a + b = 1

The question: for positive reals `a, b` with `a + b = 1`, prove `aᵃbᵇ + aᵇbᵃ ≤ 1` (real powers). The weighted AM-GM inequality gives `aᵃbᵇ ≤ a · a + b · b` and `aᵇbᵃ ≤ b · a + a · b`, and the two right sides add up to `(a + b)² = 1`.

Source: https://math.stackexchange.com/questions/586465
-/

namespace OMA.S_mse_586465

theorem main : ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 → a ^ a * b ^ b + a ^ b * b ^ a ≤ 1 := by
  sorry

end OMA.S_mse_586465

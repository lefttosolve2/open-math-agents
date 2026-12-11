import Mathlib

/-!
# One of a(1-b), b(1-c), c(1-a) is at most 1/4

The question: for all positive reals `a, b, c`, show `a(1-b) ≤ 1/4` or `b(1-c) ≤ 1/4` or `c(1-a) ≤ 1/4`.

Source: https://math.stackexchange.com/questions/871288
-/

namespace OMA.S_mse_871288

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a * (1 - b) ≤ 1 / 4 ∨ b * (1 - c) ≤ 1 / 4 ∨ c * (1 - a) ≤ 1 / 4 := by
  sorry

end OMA.S_mse_871288

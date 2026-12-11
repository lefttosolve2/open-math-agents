import Mathlib

/-!
# a + b + ad ≥ c + d + bc given a ≥ c, a + b ≥ c + d on [0, 1]

The question: let `0 ≤ a, b, c, d ≤ 1` with `a ≥ c` and `a + b ≥ c + d`. Show `a + b + ad ≥ c + d + bc`.

Source: https://math.stackexchange.com/questions/751108
-/

namespace OMA.S_mse_751108

theorem main : ∀ a b c d : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 → 0 ≤ d → d ≤ 1 → c ≤ a → c + d ≤ a + b → c + d + b * c ≤ a + b + a * d := by
  sorry

end OMA.S_mse_751108

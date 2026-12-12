import Mathlib

/-!
# a³ + b³ + c³ − 3abc ≥ 2((b+c)/2 − a)³ for a, b, c ≥ 0

The question: let `a, b, c ≥ 0`; show that `a³ + b³ + c³ − 3abc ≥ 2((b + c)/2 − a)³`.

Source: https://math.stackexchange.com/questions/497668
-/

namespace OMA.S_mse_497668

theorem main : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c ≥ 2 * ((b + c) / 2 - a) ^ 3 := by
  sorry

end OMA.S_mse_497668

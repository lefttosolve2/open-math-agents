import Mathlib

/-!
# If a² + b² = 1 and c² + d² = 1 then ac + bd ≤ 1

The question asks to prove `ac + bd ≤ 1` when `a² + b² = 1` and `c² + d² = 1`.
Formalized here for real numbers.

Source: https://math.stackexchange.com/questions/1089301
-/

namespace OMA.S_mse_1089301

theorem main : ∀ a b c d : ℝ, a ^ 2 + b ^ 2 = 1 → c ^ 2 + d ^ 2 = 1 → a * c + b * d ≤ 1 := by
  sorry

end OMA.S_mse_1089301

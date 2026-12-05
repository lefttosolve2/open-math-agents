import Mathlib

/-!
# a + b + c = 3, a, b, c ≥ 0 implies 9/4 + 3abc/4 ≥ ab + bc + ca

The question: for non-negative reals `a, b, c` with `a + b + c = 3`, prove `9/4 + 3abc/4 ≥ ab + bc + ca`.

Source: https://math.stackexchange.com/questions/1027496
-/

namespace OMA.S_mse_1027496

theorem main : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 3 → a * b + b * c + c * a ≤ 9 / 4 + 3 * (a * b * c) / 4 := by
  sorry

end OMA.S_mse_1027496

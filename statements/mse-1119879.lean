import Mathlib

/-!
# a² + b² + c² = 1 implies -1/2 ≤ ab + bc + ca ≤ 1

The question: if `a² + b² + c² = 1`, prove `-1/2 ≤ ab + bc + ca ≤ 1`. Stated for real `a, b, c`.

Source: https://math.stackexchange.com/questions/1119879
-/

namespace OMA.S_mse_1119879

theorem main : ∀ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 = 1 → -1 / 2 ≤ a * b + b * c + c * a ∧ a * b + b * c + c * a ≤ 1 := by
  sorry

end OMA.S_mse_1119879

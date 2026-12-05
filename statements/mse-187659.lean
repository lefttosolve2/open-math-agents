import Mathlib

/-!
# 2 ≤ (a+b)/(c+1) + (b+c)/(a+1) + (c+a)/(b+1) ≤ 3 for a, b, c in (1/2, 1)

The question: for real `a, b, c` in the open interval `(1/2, 1)`, prove `2 ≤ (a+b)/(c+1) + (b+c)/(a+1) + (c+a)/(b+1) ≤ 3`.

Source: https://math.stackexchange.com/questions/187659
-/

namespace OMA.S_mse_187659

theorem main : ∀ a b c : ℝ, 1 / 2 < a → a < 1 → 1 / 2 < b → b < 1 → 1 / 2 < c → c < 1 → 2 ≤ (a + b) / (c + 1) + (b + c) / (a + 1) + (c + a) / (b + 1) ∧ (a + b) / (c + 1) + (b + c) / (a + 1) + (c + a) / (b + 1) ≤ 3 := by
  sorry

end OMA.S_mse_187659

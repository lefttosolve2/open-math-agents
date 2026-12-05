import Mathlib

/-!
# 1/∛((a+b)(b+c)(c+a)) ≥ 3/(2(a+b+c))

The question: show that for all `a, b, c > 0`, `1/∛((a + b)(b + c)(c + a)) ≥ 3/(2(a + b + c))`. The cube root is written as the real power `1/3`.

Source: https://math.stackexchange.com/questions/400036
-/

namespace OMA.S_mse_400036

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → 1 / ((a + b) * (b + c) * (c + a)) ^ ((1 : ℝ) / 3) ≥ 3 / (2 * (a + b + c)) := by
  sorry

end OMA.S_mse_400036

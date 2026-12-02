import Mathlib

/-!
# 2/(b+c) + 2/(c+a) + 2/(a+b) ≤ 1/a + 1/b + 1/c

The question asks to prove `2/(b+c) + 2/(c+a) + 2/(a+b) ≤ 1/a + 1/b + 1/c` for positive reals.
Formalized here for real `a b c`.

Source: https://math.stackexchange.com/questions/1908774
-/

namespace OMA.S_mse_1908774

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → 2 / (b + c) + 2 / (c + a) + 2 / (a + b) ≤ 1 / a + 1 / b + 1 / c := by
  sorry

end OMA.S_mse_1908774

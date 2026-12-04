import Mathlib

/-!
# (a+b)^2 + (b+c)^2 + (c+d)^2 = 4(ab+bc+cd) forces a = b = c = d

The question asks: if `(a+b)^2 + (b+c)^2 + (c+d)^2 = 4(ab+bc+cd)`, prove that `a, b, c, d` are all the same.
Formalized here for real `a, b, c, d`.

Source: https://math.stackexchange.com/questions/1860072
-/

namespace OMA.S_mse_1860072

theorem main : ∀ a b c d : ℝ, (a + b) ^ 2 + (b + c) ^ 2 + (c + d) ^ 2 = 4 * (a * b + b * c + c * d) → a = b ∧ b = c ∧ c = d := by
  sorry

end OMA.S_mse_1860072

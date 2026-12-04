import Mathlib

/-!
# The mediant (a+c)/(b+d) lies between a/b and c/d

The question asks to prove that for positive `a, b, c, d` the fraction `(a+c)/(b+d)` lies between `a/b` and `c/d`.
Formalized with the two fractions ordered as `a/b ≤ c/d` (the other order is the same statement with the pairs swapped).

Source: https://math.stackexchange.com/questions/1761557
-/

namespace OMA.S_mse_1761557

theorem main : ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → a / b ≤ c / d → a / b ≤ (a + c) / (b + d) ∧ (a + c) / (b + d) ≤ c / d := by
  sorry

end OMA.S_mse_1761557

import Mathlib

/-!
# (a+b)/2 - sqrt(ab) >= sqrt((a^2+b^2)/2) - (a+b)/2 for positive a, b

The question asks to show that for positive reals `a, b`, `(a+b)/2 - √(ab) ≥ √((a²+b²)/2) - (a+b)/2`.
Formalized here exactly so, with `Real.sqrt`.

Source: https://math.stackexchange.com/questions/1382988
-/

namespace OMA.S_mse_1382988

theorem main : ∀ a b : ℝ, 0 < a → 0 < b → Real.sqrt ((a ^ 2 + b ^ 2) / 2) - (a + b) / 2 ≤ (a + b) / 2 - Real.sqrt (a * b) := by
  sorry

end OMA.S_mse_1382988

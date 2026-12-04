import Mathlib

/-!
# All real roots of x^5 - 10x + 35 are negative

The question asks to show that all real roots of `P(x) = x^5 - 10x + 35` are negative.
Formalized here: every real `x` with `x^5 - 10x + 35 = 0` satisfies `x < 0`.

Source: https://math.stackexchange.com/questions/849977
-/

namespace OMA.S_mse_849977

theorem main : ∀ x : ℝ, x ^ 5 - 10 * x + 35 = 0 → x < 0 := by
  sorry

end OMA.S_mse_849977

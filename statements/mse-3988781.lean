import Mathlib

/-!
# a^3 + b^3 - 6ab = -11 implies -7/3 < a + b < -2

The question asks to prove that real numbers `a, b` with `a^3 + b^3 - 6ab = -11` satisfy `-7/3 < a + b < -2`.
Formalized here exactly so.

Source: https://math.stackexchange.com/questions/3988781
-/

namespace OMA.S_mse_3988781

theorem main : ∀ a b : ℝ, a ^ 3 + b ^ 3 - 6 * a * b = -11 → -7 / 3 < a + b ∧ a + b < -2 := by
  sorry

end OMA.S_mse_3988781

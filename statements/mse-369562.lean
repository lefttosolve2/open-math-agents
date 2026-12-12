import Mathlib

/-!
# 1 and 2 are zeros of x^4 - 2x^3 + 5x^2 - 16x + 12

The question asks to show that `1` and `2` are zeros of `P(x) = x^4 - 2x^3 + 5x^2 - 16x + 12`, and hence that `(x - 1)(x - 2)` is a factor of `P(x)`.
Formalized here over the reals, both parts.

Source: https://math.stackexchange.com/questions/369562
-/

namespace OMA.S_mse_369562

theorem main : let P : Polynomial ℝ := Polynomial.X ^ 4 - 2 * Polynomial.X ^ 3 + 5 * Polynomial.X ^ 2 - 16 * Polynomial.X + 12
  P.eval 1 = 0 ∧ P.eval 2 = 0 ∧ (Polynomial.X - 1) * (Polynomial.X - 2) ∣ P := by
  sorry

end OMA.S_mse_369562

import Mathlib

/-!
# (x - 1)^2 divides x^4 - ax^2 + (2a - 4)x + (3 - a)

The question asks to verify that `(x − 1)^2` is a factor of `p(x) = x^4 − ax^2 + (2a − 4)x + (3 − a)` for `a ∈ ℝ`.
Formalized here in `ℝ[X]`, the coefficient `a` written as the constant `C a`.

Source: https://math.stackexchange.com/questions/1139896
-/

namespace OMA.S_mse_1139896

theorem main : ∀ a : ℝ, (Polynomial.X - 1 : Polynomial ℝ) ^ 2 ∣ Polynomial.X ^ 4 - Polynomial.C a * Polynomial.X ^ 2 + (2 * Polynomial.C a - 4) * Polynomial.X + (3 - Polynomial.C a) := by
  sorry

end OMA.S_mse_1139896

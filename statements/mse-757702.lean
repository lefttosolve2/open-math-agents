import Mathlib

/-!
# x^2 + x + 1 divides (x + 1)^(2n+1) + x^(n+2)

The question asks to show that `(x + 1)^(2n + 1) + x^(n + 2)` is divisible by `x^2 + x + 1` without remainder. Formalized for polynomials with integer coefficients and every natural `n`.

Source: https://math.stackexchange.com/questions/757702
-/

namespace OMA.S_mse_757702

theorem main : ∀ n : ℕ, (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ) ∣ (Polynomial.X + 1) ^ (2 * n + 1) + Polynomial.X ^ (n + 2) := by
  sorry

end OMA.S_mse_757702

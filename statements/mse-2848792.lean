import Mathlib

/-!
# x^2 + 1 divides x^20 + x^15 + x^10 + x^5

The question asks to show that `f(x) = x^20 + x^15 + x^10 + x^5` is divisible by `x^2 + 1`. Formalized for polynomials with integer coefficients.

Source: https://math.stackexchange.com/questions/2848792
-/

namespace OMA.S_mse_2848792

theorem main : (Polynomial.X ^ 2 + 1 : Polynomial ℤ) ∣ Polynomial.X ^ 20 + Polynomial.X ^ 15 + Polynomial.X ^ 10 + Polynomial.X ^ 5 := by
  sorry

end OMA.S_mse_2848792

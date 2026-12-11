import Mathlib

/-!
# x³ + x² + x + 1 divides x^{4m+3} + x^{4n+2} + x^{4q+1} + x^{4s} in ℤ[x]

The question: show that `x³ + x² + x + 1 ∣ x^{4m+3} + x^{4n+2} + x^{4q+1} + x^{4s}` in `ℤ[x]` for all nonnegative integers `m, n, q, s`. Since `x⁴ − 1 = (x − 1)(x³ + x² + x + 1)` and `x⁴ − 1 ∣ x^{4k} − 1`, the difference between the sum and `x³ + x² + x + 1` is a combination of the `x^{4k} − 1`.

Source: https://math.stackexchange.com/questions/2572396
-/

namespace OMA.S_mse_2572396

theorem main : ∀ m n q s : ℕ, (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ) ∣ Polynomial.X ^ (4 * m + 3) + Polynomial.X ^ (4 * n + 2) + Polynomial.X ^ (4 * q + 1) + Polynomial.X ^ (4 * s) := by
  sorry

end OMA.S_mse_2572396

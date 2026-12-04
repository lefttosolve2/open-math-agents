import Mathlib

/-!
# x^2+2x+1 divides x^(2(2n+1)) + 2x^(2n+1) + 1

The question asks to prove that the polynomial `x^2+2x+1` divides `x^{2(2n+1)} + 2x^{2n+1} + 1` for every `n ∈ ℕ`.
Formalized here in `ℤ[X]` for every natural `n`.

Source: https://math.stackexchange.com/questions/2786213
-/

namespace OMA.S_mse_2786213

theorem main : ∀ n : ℕ, (Polynomial.X ^ 2 + 2 * Polynomial.X + 1 : Polynomial ℤ) ∣ Polynomial.X ^ (2 * (2 * n + 1)) + 2 * Polynomial.X ^ (2 * n + 1) + 1 := by
  sorry

end OMA.S_mse_2786213

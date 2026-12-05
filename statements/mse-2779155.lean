import Mathlib

/-!
# x^2 + x + 1 divides x^(3m) + x^(3n+1) + x^(3p+2) in R[x]

The question asks to prove that `x^(3m) + x^(3n+1) + x^(3p+2)` is divisible by `x^2 + x + 1` in `ℝ[x]` for all `m, n, p ∈ ℕ`.

Source: https://math.stackexchange.com/questions/2779155
-/

namespace OMA.S_mse_2779155

theorem main : ∀ m n p : ℕ, (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℝ) ∣ Polynomial.X ^ (3 * m) + Polynomial.X ^ (3 * n + 1) + Polynomial.X ^ (3 * p + 2) := by
  sorry

end OMA.S_mse_2779155

import Mathlib

/-!
# If a divides x^n − 1 and x^m − 1 then a is coprime to x

The question asks to prove that if `a` divides `x^n − 1` and `x^m − 1`, then `a` is coprime with `x`.
Formalized here over the integers with `n, m ≥ 1` (for `n = m = 0` both are `0` and the claim fails), coprimality as `IsCoprime a x`.

Source: https://math.stackexchange.com/questions/934050
-/

namespace OMA.S_mse_934050

theorem main : ∀ (a x : ℤ) (m n : ℕ), 1 ≤ m → 1 ≤ n → a ∣ x ^ n - 1 → a ∣ x ^ m - 1 → IsCoprime a x := by
  sorry

end OMA.S_mse_934050

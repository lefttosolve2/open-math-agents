import Mathlib

/-!
# p divides ab^p − ba^p

The question asks: let `p` be a prime; prove that `p` divides `ab^p − ba^p` for all integers `a` and `b`.

Source: https://math.stackexchange.com/questions/123910
-/

namespace OMA.S_mse_123910

theorem main : ∀ p : ℕ, p.Prime → ∀ a b : ℤ, (p : ℤ) ∣ a * b ^ p - b * a ^ p := by
  sorry

end OMA.S_mse_123910

import Mathlib

/-!
# If p > 3 is prime and gcd(a, 24p) = 1 then a^(p−1) ≡ 1 (mod 24p)

The question asks to prove: if `p` is a prime greater than `3` and `gcd(a, 24·p) = 1`, then `a^(p−1) ≡ 1 (mod 24·p)`.
Formalized here for an integer `a`, as `24p ∣ a^(p−1) − 1`.

Source: https://math.stackexchange.com/questions/87988
-/

namespace OMA.S_mse_87988

theorem main : ∀ p : ℕ, p.Prime → 3 < p → ∀ a : ℤ, Int.gcd a (24 * p) = 1 → (24 * p : ℤ) ∣ a ^ (p - 1) - 1 := by
  sorry

end OMA.S_mse_87988

import Mathlib

/-!
# pq divides a^(pq) - a^q - a^p + a for distinct primes p, q

The question asks to show that if `p` and `q` are distinct primes and `a` is any integer, then `pq ∣ a^(pq) - a^q - a^p + a`.

Source: https://math.stackexchange.com/questions/1209598
-/

namespace OMA.S_mse_1209598

theorem main : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∀ a : ℤ, ((p : ℤ) * q) ∣ a ^ (p * q) - a ^ q - a ^ p + a := by
  sorry

end OMA.S_mse_1209598

import Mathlib

/-!
# If p | (aq)^2 and gcd(a, p) = 1 then p = q

The question asks to prove that if `p ∣ (aq)^2` and `(a, p) = 1` then `p = q`, where `p, q` are primes. Formalized for natural numbers `a`.

Source: https://math.stackexchange.com/questions/1037660
-/

namespace OMA.S_mse_1037660

theorem main : ∀ p q a : ℕ, p.Prime → q.Prime → p ∣ (a * q) ^ 2 → Nat.Coprime a p → p = q := by
  sorry

end OMA.S_mse_1037660

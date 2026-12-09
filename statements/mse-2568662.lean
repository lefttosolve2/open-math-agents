import Mathlib

/-!
# Primes p > 5 dividing 14^19 + 1 are ≡ 1 mod 38

The question asks to show that if `p > 5` is a prime dividing `n = 14^19 + 1`, then `p ≡ 1 (mod 38)`.

Source: https://math.stackexchange.com/questions/2568662
-/

namespace OMA.S_mse_2568662

theorem main : ∀ p : ℕ, p.Prime → 5 < p → p ∣ 14 ^ 19 + 1 → p % 38 = 1 := by
  sorry

end OMA.S_mse_2568662

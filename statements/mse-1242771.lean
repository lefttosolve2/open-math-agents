import Mathlib

/-!
# No prime p divides 2^p - 1

The question asks for all primes `p` with `p ∣ 2^p - 1`. The answer: there are none.

Source: https://math.stackexchange.com/questions/1242771
-/

namespace OMA.S_mse_1242771

theorem main : ∀ p : ℕ, p.Prime → ¬ p ∣ 2 ^ p - 1 := by
  sorry

end OMA.S_mse_1242771

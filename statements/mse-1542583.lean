import Mathlib

/-!
# 16320 divides p^32 − 1 for primes p > 17

The question asks to show that for a prime `p > 17`, `p^32 − 1` is divisible by `16320`.
Formalized here over the naturals, where `p^32 ≥ 1` so the subtraction is exact.

Source: https://math.stackexchange.com/questions/1542583
-/

namespace OMA.S_mse_1542583

theorem main : ∀ p : ℕ, p.Prime → 17 < p → 16320 ∣ p ^ 32 - 1 := by
  sorry

end OMA.S_mse_1542583

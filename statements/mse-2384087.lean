import Mathlib

/-!
# 43 divides 7^p - 6^p - 1 for primes p > 3

The question asks why `7^p - 6^p - 1` is divisible by `43` for a prime `p > 3`.
Formalized here: for a prime `p` with `3 < p`, `(43 : ℤ) ∣ 7 ^ p - 6 ^ p - 1`.

Source: https://math.stackexchange.com/questions/2384087
-/

namespace OMA.S_mse_2384087

theorem main : ∀ p : ℕ, p.Prime → 3 < p → (43 : ℤ) ∣ 7 ^ p - 6 ^ p - 1 := by
  sorry

end OMA.S_mse_2384087

import Mathlib

/-!
# For a prime p ≥ 3, p divides 2(p − 3)! + 1

The question asks: if `p` is a prime number, show that `2(p − 3)! + 1` is a multiple of `p`.
Formalized here for primes `p ≥ 3`; the bound is added because `(p − 3)!` is undefined for `p = 2` (and with truncated subtraction the claim `2 ∣ 3` would be false).

Source: https://math.stackexchange.com/questions/2068535
-/

namespace OMA.S_mse_2068535

theorem main : ∀ p : ℕ, p.Prime → 3 ≤ p → p ∣ 2 * Nat.factorial (p - 3) + 1 := by
  sorry

end OMA.S_mse_2068535

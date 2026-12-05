import Mathlib

/-!
# 42p divides 3^p − 2^p − 1 for primes p > 3

The question asks to prove that `42p ∣ 3^p − 2^p − 1` for every prime `p > 3`.
Formalized here in the integers.

Source: https://math.stackexchange.com/questions/2203841
-/

namespace OMA.S_mse_2203841

theorem main : ∀ p : ℕ, p.Prime → 3 < p → (42 * p : ℤ) ∣ 3 ^ p - 2 ^ p - 1 := by
  sorry

end OMA.S_mse_2203841

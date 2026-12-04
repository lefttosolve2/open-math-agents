import Mathlib

/-!
# If m, n are coprime then gcd(m + n, m^2 + n^2) is 1 or 2

The question asks to prove that the greatest common factor of `m + n` and `m² + n²` is `1` or `2` when `m` and `n` are relatively prime natural numbers.

Source: https://math.stackexchange.com/questions/1225647
-/

namespace OMA.S_mse_1225647

theorem main : ∀ m n : ℕ, Nat.Coprime m n → Nat.gcd (m + n) (m ^ 2 + n ^ 2) = 1 ∨ Nat.gcd (m + n) (m ^ 2 + n ^ 2) = 2 := by
  sorry

end OMA.S_mse_1225647

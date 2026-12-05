import Mathlib

/-!
# gcd(M, N) · lcm(M, N) = M · N

The question asks for a proof that `gcd(M, N) · lcm(M, N) = M · N`.
Formalized here: that identity for natural numbers `M, N`.

Source: https://math.stackexchange.com/questions/470807
-/

namespace OMA.S_mse_470807

theorem main : ∀ m n : ℕ, Nat.gcd m n * Nat.lcm m n = m * n := by
  sorry

end OMA.S_mse_470807

import Mathlib

/-!
# gcd(a^n - 1, a^m - 1) = a^gcd(n, m) - 1

The question asks for a proof that `gcd(a^n - 1, a^m - 1) = a^gcd(n,m) - 1`.
Formalized here: for natural numbers `a > 1` and `n, m`, the identity holds.

Source: https://math.stackexchange.com/questions/7473
-/

namespace OMA.S_mse_7473

theorem main : ∀ a n m : ℕ, 1 < a → Nat.gcd (a ^ n - 1) (a ^ m - 1) = a ^ Nat.gcd n m - 1 := by
  sorry

end OMA.S_mse_7473

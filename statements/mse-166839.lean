import Mathlib

/-!
# gcd(a, b) = 1 implies gcd(a^n, b^n) = 1

The question asks for a proof that if `gcd(a, b) = 1` then `gcd(a^n, b^n) = 1`.
Formalized here: for natural numbers `a b n` with `Nat.gcd a b = 1`, `Nat.gcd (a ^ n) (b ^ n) = 1`.

Source: https://math.stackexchange.com/questions/166839
-/

namespace OMA.S_mse_166839

theorem main : ∀ a b n : ℕ, Nat.gcd a b = 1 → Nat.gcd (a ^ n) (b ^ n) = 1 := by
  sorry

end OMA.S_mse_166839

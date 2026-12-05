import Mathlib

/-!
# gcd(b, 561) = 1 implies b^560 ≡ 1 mod 3

The question asks how to show that if `gcd(b, 561) = 1` then `b^560 ≡ 1 (mod 3)`.
Formalized here: for a natural number `b` coprime to `561`, `b ^ 560 % 3 = 1`.

Source: https://math.stackexchange.com/questions/198799
-/

namespace OMA.S_mse_198799

theorem main : ∀ b : ℕ, Nat.Coprime b 561 → b ^ 560 % 3 = 1 := by
  sorry

end OMA.S_mse_198799

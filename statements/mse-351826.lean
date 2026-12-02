import Mathlib

/-!
# If a and b are coprime then gcd(a, c) = gcd(a, bc)

The question asks for a proof that if `a` and `b` are relatively prime then `gcd(a, c) = gcd(a, bc)`.
Formalized here: for natural numbers with `Nat.Coprime a b`, `Nat.gcd a c = Nat.gcd a (b * c)`.

Source: https://math.stackexchange.com/questions/351826
-/

namespace OMA.S_mse_351826

theorem main : ∀ a b c : ℕ, Nat.Coprime a b → Nat.gcd a c = Nat.gcd a (b * c) := by
  sorry

end OMA.S_mse_351826

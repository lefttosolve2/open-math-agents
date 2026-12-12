import Mathlib

/-!
# gcd(gcd(a, b), c) = gcd(a, gcd(b, c))

The question asks for a proof that `gcd(a, b, c)` can be computed as `gcd(gcd(a, b), c)` or as `gcd(a, gcd(b, c))`.
Formalized here: for natural numbers `a b c`, `Nat.gcd (Nat.gcd a b) c = Nat.gcd a (Nat.gcd b c)`.

Source: https://math.stackexchange.com/questions/66625
-/

namespace OMA.S_mse_66625

theorem main : ∀ a b c : ℕ, Nat.gcd (Nat.gcd a b) c = Nat.gcd a (Nat.gcd b c) := by
  sorry

end OMA.S_mse_66625

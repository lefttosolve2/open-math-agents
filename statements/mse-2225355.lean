import Mathlib

/-!
# gcd(a, b) · gcd(c, d) = gcd(ac, ad, bc, bd)

The question asks how to prove `gcd(a, b) · gcd(c, d) = gcd(ac, ad, bc, bd)`.
Formalized here for natural numbers, with the four-term gcd written as `gcd(gcd(ac, ad), gcd(bc, bd))`.

Source: https://math.stackexchange.com/questions/2225355
-/

namespace OMA.S_mse_2225355

theorem main : ∀ a b c d : ℕ, Nat.gcd a b * Nat.gcd c d = Nat.gcd (Nat.gcd (a * c) (a * d)) (Nat.gcd (b * c) (b * d)) := by
  sorry

end OMA.S_mse_2225355

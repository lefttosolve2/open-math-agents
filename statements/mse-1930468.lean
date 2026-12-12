import Mathlib

/-!
# If a, b, c are pairwise coprime then gcd(bc, ac, ab) = 1

The question asks to prove that if `gcd(a, b) = gcd(b, c) = gcd(a, c) = 1` then `gcd(bc, ac, ab) = 1`.
Formalized here for natural numbers, with the three-term gcd written as `gcd(gcd(bc, ac), ab)`.

Source: https://math.stackexchange.com/questions/1930468
-/

namespace OMA.S_mse_1930468

theorem main : ∀ a b c : ℕ, Nat.gcd a b = 1 → Nat.gcd b c = 1 → Nat.gcd a c = 1 → Nat.gcd (Nat.gcd (b * c) (a * c)) (a * b) = 1 := by
  sorry

end OMA.S_mse_1930468

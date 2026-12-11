import Mathlib

/-!
# The only primitive Pythagorean triple in arithmetic progression is (3, 4, 5)

The question asks whether primitive Pythagorean triples other than `(3, 4, 5)` can form an arithmetic progression. None can.
Formalized here for naturals `0 < a < b < c` with `b − a = c − b`, `a² + b² = c²` and `gcd(a, b, c) = 1`: then `(a, b, c) = (3, 4, 5)`.

Source: https://math.stackexchange.com/questions/3788477
-/

namespace OMA.S_mse_3788477

theorem main : ∀ a b c : ℕ, 0 < a → a < b → b < c → b - a = c - b → a ^ 2 + b ^ 2 = c ^ 2 → Nat.gcd (Nat.gcd a b) c = 1 → a = 3 ∧ b = 4 ∧ c = 5 := by
  sorry

end OMA.S_mse_3788477

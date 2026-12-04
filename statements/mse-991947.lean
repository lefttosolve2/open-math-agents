import Mathlib

/-!
# No three primes form a Pythagorean triple

The question asks: if `a`, `b`, `c` are prime numbers, prove that `a^2 + b^2 ≠ c^2`.
Formalized here for natural-number primes.

Source: https://math.stackexchange.com/questions/991947
-/

namespace OMA.S_mse_991947

theorem main : ∀ a b c : ℕ, a.Prime → b.Prime → c.Prime → a ^ 2 + b ^ 2 ≠ c ^ 2 := by
  sorry

end OMA.S_mse_991947

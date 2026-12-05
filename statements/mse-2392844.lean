import Mathlib

/-!
# No three primes satisfy a^2 + b^2 = c^2

The question asks to prove that for all prime numbers `a, b, c`, `a^2 + b^2 ≠ c^2`.

Source: https://math.stackexchange.com/questions/2392844
-/

namespace OMA.S_mse_2392844

theorem main : ∀ a b c : ℕ, a.Prime → b.Prime → c.Prime → a ^ 2 + b ^ 2 ≠ c ^ 2 := by
  sorry

end OMA.S_mse_2392844

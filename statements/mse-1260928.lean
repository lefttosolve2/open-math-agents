import Mathlib

/-!
# For every prime p there are integers x, y with p | x^2 + y^2 + 1

The question asks to show that for any prime `p` there are integers `x` and `y` such that `p ∣ x^2 + y^2 + 1`.
Formalized here for natural primes `p` and integer `x, y`.

Source: https://math.stackexchange.com/questions/1260928
-/

namespace OMA.S_mse_1260928

theorem main : ∀ p : ℕ, p.Prime → ∃ x y : ℤ, (p : ℤ) ∣ x ^ 2 + y ^ 2 + 1 := by
  sorry

end OMA.S_mse_1260928

import Mathlib

/-!
# For every n ≥ 1 there is a prime with exactly n decimal digits

The question: is there, for every natural number `n`, a prime with `n` digits? Yes, for `n ≥ 1`. By Bertrand's postulate there is a prime `p` with `10ⁿ⁻¹ < p ≤ 2·10ⁿ⁻¹ < 10ⁿ`, and such a `p` has exactly `n` decimal digits.

Source: https://math.stackexchange.com/questions/1922013
-/

namespace OMA.S_mse_1922013

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = n := by
  sorry

end OMA.S_mse_1922013

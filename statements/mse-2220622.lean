import Mathlib

/-!
# If d ∣ n always gives d + 1 ∣ n + 1, then n is prime or 1

The question asks: let `n` be an integer such that for any integer `d`, if `d ∣ n` then `d + 1 ∣ n + 1`; show that `n` is a prime number or equal to `1`.
Formalized here for positive natural `n` and natural divisors `d` (over all integers, `d = −1` would force `n = −1`).

Source: https://math.stackexchange.com/questions/2220622
-/

namespace OMA.S_mse_2220622

theorem main : ∀ n : ℕ, 0 < n → (∀ d : ℕ, d ∣ n → d + 1 ∣ n + 1) → n.Prime ∨ n = 1 := by
  sorry

end OMA.S_mse_2220622

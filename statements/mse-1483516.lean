import Mathlib

/-!
# Every prime divisor of n! + 1 is odd and greater than n

The question asks to show that for `n > 1` every prime divisor of `n! + 1` is an odd integer greater than `n`.
Formalized here: for `1 < n` and a prime `p ∣ n! + 1`, `Odd p ∧ n < p`.

Source: https://math.stackexchange.com/questions/1483516
-/

namespace OMA.S_mse_1483516

theorem main : ∀ n p : ℕ, 1 < n → p.Prime → p ∣ n.factorial + 1 → Odd p ∧ n < p := by
  sorry

end OMA.S_mse_1483516

import Mathlib

/-!
# 2^(ab) - 1 is not prime when a, b are not 1

The question asks to prove that `n = 2^k - 1` is not a prime number when `k = ab` with `a ≠ 1` and `b ≠ 1`.
Formalized here for natural `a, b ≥ 2` (for `a = 0` or `b = 0` the number is `0`, which is not prime either).

Source: https://math.stackexchange.com/questions/104316
-/

namespace OMA.S_mse_104316

theorem main : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → ¬ (2 ^ (a * b) - 1).Prime := by
  sorry

end OMA.S_mse_104316

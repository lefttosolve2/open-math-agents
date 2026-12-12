import Mathlib

/-!
# 27 divides 2^(5n+1) + 5^(n+2)

The question asks to prove that `2^(5n+1) + 5^(n+2)` is divisible by `27` for every positive integer `n`. Formalized for every natural `n` (it holds at `n = 0` too).

Source: https://math.stackexchange.com/questions/2642314
-/

namespace OMA.S_mse_2642314

theorem main : ∀ n : ℕ, 27 ∣ 2 ^ (5 * n + 1) + 5 ^ (n + 2) := by
  sorry

end OMA.S_mse_2642314

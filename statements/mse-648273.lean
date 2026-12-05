import Mathlib

/-!
# 3 divides 2^(2n) - 1

The question asks to prove that `2^(2n) - 1` is divisible by `3` whenever `n` is a positive integer.

Source: https://math.stackexchange.com/questions/648273
-/

namespace OMA.S_mse_648273

theorem main : ∀ n : ℕ, 1 ≤ n → 3 ∣ 2 ^ (2 * n) - 1 := by
  sorry

end OMA.S_mse_648273

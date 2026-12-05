import Mathlib

/-!
# 5 · 2^n is a sum of two nonzero squares

The question asks for a proof that `5 · 2^n`, where `n` is a nonnegative integer, is always the sum of two squares of nonzero integers.

Source: https://math.stackexchange.com/questions/1058568
-/

namespace OMA.S_mse_1058568

theorem main : ∀ n : ℕ, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ 5 * 2 ^ n = a ^ 2 + b ^ 2 := by
  sorry

end OMA.S_mse_1058568

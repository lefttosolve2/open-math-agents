import Mathlib

/-!
# Σ_{k=1}^n (-1)^k 2^{2k}/3 = 4((-4)^n - 1)/15

The question asks for the value of `Σ_{k=1}^n (-1)^k · 2^{2k} / 3`. Answer: `4((-4)^n - 1)/15`.

Source: https://math.stackexchange.com/questions/4249294
-/

namespace OMA.S_mse_4249294

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, ((-1 : ℝ) ^ k * 2 ^ (2 * k) / 3) = 4 * ((-4 : ℝ) ^ n - 1) / 15 := by
  sorry

end OMA.S_mse_4249294

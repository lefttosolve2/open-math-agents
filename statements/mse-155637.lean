import Mathlib

/-!
# 4^(2n) + 10n - 1 is a multiple of 25

The question asks to prove that if `n` is a positive integer then `4^{2n} + 10n - 1` is a multiple of `25`.
Formalized here for natural `n ≥ 1`.

Source: https://math.stackexchange.com/questions/155637
-/

namespace OMA.S_mse_155637

theorem main : ∀ n : ℕ, 1 ≤ n → 25 ∣ 4 ^ (2 * n) + 10 * n - 1 := by
  sorry

end OMA.S_mse_155637

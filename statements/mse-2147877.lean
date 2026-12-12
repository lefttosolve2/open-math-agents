import Mathlib

/-!
# 5^(2n) - 4^(2n) is divisible by 9

The question asks to prove that for all integers `n ≥ 1`, `5^{2n} - 4^{2n}` is divisible by `9`.
Formalized here for natural `n ≥ 1`.

Source: https://math.stackexchange.com/questions/2147877
-/

namespace OMA.S_mse_2147877

theorem main : ∀ n : ℕ, 1 ≤ n → 9 ∣ 5 ^ (2 * n) - 4 ^ (2 * n) := by
  sorry

end OMA.S_mse_2147877

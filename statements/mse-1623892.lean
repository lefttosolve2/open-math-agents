import Mathlib

/-!
# 3^x + 3^(x-2) is divisible by 10 for x > 1

The question asks to prove that `3^x + 3^(x-2)` ends in `0`, i.e. is divisible by `10`, for every integer `x > 1`.

Source: https://math.stackexchange.com/questions/1623892
-/

namespace OMA.S_mse_1623892

theorem main : ∀ x : ℕ, 1 < x → 10 ∣ 3 ^ x + 3 ^ (x - 2) := by
  sorry

end OMA.S_mse_1623892

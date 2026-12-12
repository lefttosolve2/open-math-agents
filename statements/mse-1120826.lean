import Mathlib

/-!
# 9 divides 2^(3^n) + 1 for n ≥ 1

The question asks to prove that `2^(3^n) + 1` is divisible by `9` for `n ≥ 1`.

Source: https://math.stackexchange.com/questions/1120826
-/

namespace OMA.S_mse_1120826

theorem main : ∀ n : ℕ, 1 ≤ n → 9 ∣ 2 ^ (3 ^ n) + 1 := by
  sorry

end OMA.S_mse_1120826

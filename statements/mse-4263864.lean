import Mathlib

/-!
# 2^(2^n) + 5 is divisible by 3 for all n ≥ 1

The question asks to show that `2^(2^n) + 5` is divisible by `3` for all `n ≥ 1`.

Source: https://math.stackexchange.com/questions/4263864
-/

namespace OMA.S_mse_4263864

theorem main : ∀ n : ℕ, 1 ≤ n → 3 ∣ 2 ^ (2 ^ n) + 5 := by
  sorry

end OMA.S_mse_4263864

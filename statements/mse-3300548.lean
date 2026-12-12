import Mathlib

/-!
# 3^n + 8^n is not divisible by 5

The question asks to prove that `3^n + 8^n` is not divisible by `5` for every natural number `n`.

Source: https://math.stackexchange.com/questions/3300548
-/

namespace OMA.S_mse_3300548

theorem main : ∀ n : ℕ, ¬ 5 ∣ 3 ^ n + 8 ^ n := by
  sorry

end OMA.S_mse_3300548

import Mathlib

/-!
# 17 divides 2^n 3^(2n) - 1

The question asks to prove that `2ⁿ·3²ⁿ − 1` is divisible by `17` for every natural number `n`.

Source: https://math.stackexchange.com/questions/487843
-/

namespace OMA.S_mse_487843

theorem main : ∀ n : ℕ, 17 ∣ 2 ^ n * 3 ^ (2 * n) - 1 := by
  sorry

end OMA.S_mse_487843

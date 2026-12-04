import Mathlib

/-!
# 7 divides 4^(2^n) + 2^(2^n) + 1

The question asks how to prove that `4^{2^n} + 2^{2^n} + 1` is divisible by `7`.
Formalized here for every natural `n`.

Source: https://math.stackexchange.com/questions/1035820
-/

namespace OMA.S_mse_1035820

theorem main : ∀ n : ℕ, 7 ∣ 4 ^ 2 ^ n + 2 ^ 2 ^ n + 1 := by
  sorry

end OMA.S_mse_1035820

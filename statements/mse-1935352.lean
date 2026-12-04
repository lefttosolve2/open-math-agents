import Mathlib

/-!
# 5 divides 1^n + 2^n + 3^n + 4^n iff 4 does not divide n

The question asks to show that `1^n + 2^n + 3^n + 4^n` is divisible by `5` if and only if `n` is not divisible by `4`.
Formalized here for natural numbers `n`.

Source: https://math.stackexchange.com/questions/1935352
-/

namespace OMA.S_mse_1935352

theorem main : ∀ n : ℕ, 5 ∣ 1 ^ n + 2 ^ n + 3 ^ n + 4 ^ n ↔ ¬ 4 ∣ n := by
  sorry

end OMA.S_mse_1935352

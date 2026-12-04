import Mathlib

/-!
# 9 divides 13^n · 14 + 13 · 2^(2n)

The question asks to prove that `13^n · 14 + 13 · 2^(2n)` is divisible by `9` for every nonnegative integer `n`.
Formalized here for every natural `n`.

Source: https://math.stackexchange.com/questions/4377955
-/

namespace OMA.S_mse_4377955

theorem main : ∀ n : ℕ, 9 ∣ 13 ^ n * 14 + 13 * 2 ^ (2 * n) := by
  sorry

end OMA.S_mse_4377955

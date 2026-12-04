import Mathlib

/-!
# 11 divides 10^n - 1 for every even natural n

The question asks to prove that `10^n - 1` is divisible by 11 for every even natural number `n` (the poster takes `0 ∉ ℕ`).
Formalized here for natural `n > 0` with `Even n`.

Source: https://math.stackexchange.com/questions/605774
-/

namespace OMA.S_mse_605774

theorem main : ∀ n : ℕ, 0 < n → Even n → 11 ∣ 10 ^ n - 1 := by
  sorry

end OMA.S_mse_605774

import Mathlib

/-!
# 9 divides 2^n + 5^n + 56 for odd n

The question asks to prove `9 ∣ 2^n + 5^n + 56` where `n` is odd. Formalized for odd natural numbers `n`.

Source: https://math.stackexchange.com/questions/4206716
-/

namespace OMA.S_mse_4206716

theorem main : ∀ n : ℕ, Odd n → 9 ∣ 2 ^ n + 5 ^ n + 56 := by
  sorry

end OMA.S_mse_4206716

import Mathlib

/-!
# If n is divisible by neither 2 nor 3 then 24 divides n^2 - 1

The question asks to show that if `n` is not divisible by `2` or by `3`, then `n^2 - 1` is divisible by `24`.
Formalized here for all integers `n`.

Source: https://math.stackexchange.com/questions/585001
-/

namespace OMA.S_mse_585001

theorem main : ∀ n : ℤ, ¬ (2 : ℤ) ∣ n → ¬ (3 : ℤ) ∣ n → (24 : ℤ) ∣ n ^ 2 - 1 := by
  sorry

end OMA.S_mse_585001

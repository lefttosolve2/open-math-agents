import Mathlib

/-!
# a^2 + b^2 + c^2 - 7 is never divisible by 8

The question asks to prove that if we decrease by `7` the sum of squares of any three natural numbers, the result cannot be divisible by `8`.
Formalized here for natural `a, b, c`, with the subtraction done in `ℤ` (so it is a true decrease even when the sum is below `7`).

Source: https://math.stackexchange.com/questions/3588455
-/

namespace OMA.S_mse_3588455

theorem main : ∀ a b c : ℕ, ¬ (8 : ℤ) ∣ (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 - 7 := by
  sorry

end OMA.S_mse_3588455

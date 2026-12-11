import Mathlib

/-!
# For a prime n > 3, 7 does not divide 2^n - 1

The question asks to show that if `n > 3` is prime, then `2^n - 1` is not divisible by `7`.

Source: https://math.stackexchange.com/questions/359732
-/

namespace OMA.S_mse_359732

theorem main : ∀ n : ℕ, n.Prime → 3 < n → ¬ 7 ∣ 2 ^ n - 1 := by
  sorry

end OMA.S_mse_359732

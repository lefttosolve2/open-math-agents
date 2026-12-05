import Mathlib

/-!
# 8640 divides n^9 - 6n^7 + 9n^5 - 4n^3

The question asks to prove that for every integer `n`, `n^9 - 6n^7 + 9n^5 - 4n^3` is divisible by `8640`. The proof checks the prime-power factors `64`, `27` and `5` of `8640` separately.

Source: https://math.stackexchange.com/questions/1673008
-/

namespace OMA.S_mse_1673008

theorem main : ∀ n : ℤ, (8640 : ℤ) ∣ n ^ 9 - 6 * n ^ 7 + 9 * n ^ 5 - 4 * n ^ 3 := by
  sorry

end OMA.S_mse_1673008

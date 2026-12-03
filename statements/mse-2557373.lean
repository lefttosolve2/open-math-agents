import Mathlib

/-!
# a and a^(4n+1) have the same last digit

For any natural number `a` and any `n`, the numbers `a` and `a^(4n+1)` have the same last digit.

Source: https://math.stackexchange.com/questions/2557373
-/

namespace OMA.S_mse_2557373

theorem main : ∀ (a n : ℕ), a ^ (4 * n + 1) % 10 = a % 10 := by
  sorry

end OMA.S_mse_2557373

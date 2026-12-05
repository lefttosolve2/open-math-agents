import Mathlib

/-!
# n^2 + 4 is never divisible by 7

The question asks to prove that for any integer `n`, `n^2 + 4` is not divisible by `7`.

Source: https://math.stackexchange.com/questions/2422879
-/

namespace OMA.S_mse_2422879

theorem main : ∀ n : ℤ, ¬ (7 : ℤ) ∣ n ^ 2 + 4 := by
  sorry

end OMA.S_mse_2422879

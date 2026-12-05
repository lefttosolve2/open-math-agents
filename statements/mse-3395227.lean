import Mathlib

/-!
# n² + 5n + 16 is never divisible by 169

The question asks to prove that `n² + 5n + 16` is not divisible by `169` for any integer `n`.

Source: https://math.stackexchange.com/questions/3395227
-/

namespace OMA.S_mse_3395227

theorem main : ∀ n : ℤ, ¬ (169 : ℤ) ∣ n ^ 2 + 5 * n + 16 := by
  sorry

end OMA.S_mse_3395227

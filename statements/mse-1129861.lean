import Mathlib

/-!
# n^2 + 5 is never divisible by 4

The question asks to prove that for any integer `n`, `n² + 5` is not divisible by `4`.

Source: https://math.stackexchange.com/questions/1129861
-/

namespace OMA.S_mse_1129861

theorem main : ∀ n : ℤ, ¬ 4 ∣ n ^ 2 + 5 := by
  sorry

end OMA.S_mse_1129861

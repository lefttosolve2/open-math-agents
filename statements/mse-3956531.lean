import Mathlib

/-!
# 2^n > n² - 2 for n > 2

The question: prove by induction that `2^n > n² - 2` for integers `n > 2`.

Source: https://math.stackexchange.com/questions/3956531
-/

namespace OMA.S_mse_3956531

theorem main : ∀ n : ℕ, 3 ≤ n → (n : ℤ) ^ 2 - 2 < 2 ^ n := by
  sorry

end OMA.S_mse_3956531

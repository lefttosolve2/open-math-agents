import Mathlib

/-!
# (1 + 1/n)^n < n for n ≥ 3

The question asks to prove `(1 + 1/n)^n < n` for all integers `n ≥ 3`.

Source: https://math.stackexchange.com/questions/669380
-/

namespace OMA.S_mse_669380

theorem main : ∀ n : ℕ, 3 ≤ n → (1 + 1 / (n : ℝ)) ^ n < n := by
  sorry

end OMA.S_mse_669380

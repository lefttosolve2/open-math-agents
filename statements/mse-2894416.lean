import Mathlib

/-!
# If |b| < 1/n for every positive integer n then b = 0

The question asks to prove that `b = 0` if `|b| < 1/n` for every positive integer `n`.
Formalized here for real `b`.

Source: https://math.stackexchange.com/questions/2894416
-/

namespace OMA.S_mse_2894416

theorem main : ∀ b : ℝ, (∀ n : ℕ, 0 < n → |b| < 1 / n) → b = 0 := by
  sorry

end OMA.S_mse_2894416

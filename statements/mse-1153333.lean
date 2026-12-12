import Mathlib

/-!
# 19 · 8^n + 17 is not prime for positive integers n

The question asks to prove that `19 · 8^n + 17` is not prime for every positive integer `n`.

Source: https://math.stackexchange.com/questions/1153333
-/

namespace OMA.S_mse_1153333

theorem main : ∀ n : ℕ, 0 < n → ¬ (19 * 8 ^ n + 17).Prime := by
  sorry

end OMA.S_mse_1153333

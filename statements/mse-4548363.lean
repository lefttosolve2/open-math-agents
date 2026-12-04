import Mathlib

/-!
# Every n > 43 is 6x + 9y + 20z with natural x, y, z

The question asks to show that every `n > 43` can be written as `n = 6x + 9y + 20z` (with nonnegative integers `x, y, z`).
Formalized here over `ℕ`.

Source: https://math.stackexchange.com/questions/4548363
-/

namespace OMA.S_mse_4548363

theorem main : ∀ n : ℕ, 43 < n → ∃ x y z : ℕ, n = 6 * x + 9 * y + 20 * z := by
  sorry

end OMA.S_mse_4548363

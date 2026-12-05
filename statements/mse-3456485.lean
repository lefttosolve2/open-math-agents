import Mathlib

/-!
# 9 divides (3n + 1)7^n - 1

The question asks to prove by induction that `(3n + 1)7^n - 1` is divisible by `9` for integral `n > 0`. Computed in `ℤ`.

Source: https://math.stackexchange.com/questions/3456485
-/

namespace OMA.S_mse_3456485

theorem main : ∀ n : ℕ, 0 < n → (9 : ℤ) ∣ (3 * n + 1) * 7 ^ n - 1 := by
  sorry

end OMA.S_mse_3456485

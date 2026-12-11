import Mathlib

/-!
# 2^m - 1 does not divide 2^n + 1 for m > 2

The question asks to show that for positive integers `m, n` with `m > 2`, `2^m - 1` does not divide `2^n + 1`.

Source: https://math.stackexchange.com/questions/1862046
-/

namespace OMA.S_mse_1862046

theorem main : ∀ m n : ℕ, 2 < m → 0 < n → ¬ (2 ^ m - 1 ∣ 2 ^ n + 1) := by
  sorry

end OMA.S_mse_1862046

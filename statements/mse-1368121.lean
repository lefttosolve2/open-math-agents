import Mathlib

/-!
# 114ⁿ − 1 is not a sum of three squares for n > 2

The question asks how to show that `N = 114ⁿ − 1` cannot be written as a sum of `3` squares for every natural number `n > 2`.
Formalized here with squares of integers.

Source: https://math.stackexchange.com/questions/1368121
-/

namespace OMA.S_mse_1368121

theorem main : ∀ n : ℕ, 2 < n → ¬ ∃ a b c : ℤ, (114 : ℤ) ^ n - 1 = a ^ 2 + b ^ 2 + c ^ 2 := by
  sorry

end OMA.S_mse_1368121

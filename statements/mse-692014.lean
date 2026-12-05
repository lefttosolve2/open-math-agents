import Mathlib

/-!
# 3a^2 - 1 is never a perfect square

The question asks to prove that `3a² - 1` is never a perfect square when `a` is an integer.
Formalized here: for all integers `a` and `n`, `n ^ 2 ≠ 3 * a ^ 2 - 1`.

Source: https://math.stackexchange.com/questions/692014
-/

namespace OMA.S_mse_692014

theorem main : ∀ a n : ℤ, n ^ 2 ≠ 3 * a ^ 2 - 1 := by
  sorry

end OMA.S_mse_692014

import Mathlib

/-!
# log₂ 3 is irrational

The question: prove that `log₂(3)` is irrational. If `log₂ 3 = a/b` with `a, b` positive integers, then `2^a = 3^b`, which is impossible because the left side is even and the right side is odd.

Source: https://math.stackexchange.com/questions/2809493
-/

namespace OMA.S_mse_2809493

theorem main : Irrational (Real.logb 2 3) := by
  sorry

end OMA.S_mse_2809493

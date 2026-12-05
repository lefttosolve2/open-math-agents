import Mathlib

/-!
# Integer values of (n^2-9)/(n^2-5n+4)

The question asks for all integers n such that (n^2 - 9)/(n^2 - 5n + 4) is an integer.
Formalized here: the integers n for which n^2 - 5n + 4 is nonzero and divides n^2 - 9 are exactly -3, 3 and 5.

Source: https://math.stackexchange.com/questions/1015818
-/

namespace OMA.S_mse_1015818

theorem main : {n : ℤ | n ^ 2 - 5 * n + 4 ≠ 0 ∧ (n ^ 2 - 5 * n + 4) ∣ (n ^ 2 - 9)} = {-3, 3, 5} := by
  sorry

end OMA.S_mse_1015818

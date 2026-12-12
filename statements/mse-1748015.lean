import Mathlib

/-!
# x^5 - y^2 = 4 has no integer solutions

The question asks to prove that the Diophantine equation `x^5 - y^2 = 4` has no integer solutions. Modulo `11`, fifth powers are `0, ±1` and `4` more than a square is never one of them.

Source: https://math.stackexchange.com/questions/1748015
-/

namespace OMA.S_mse_1748015

theorem main : ¬ ∃ x y : ℤ, x ^ 5 - y ^ 2 = 4 := by
  sorry

end OMA.S_mse_1748015

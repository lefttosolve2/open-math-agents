import Mathlib

/-!
# x^2015 − y^2016 = 2115 has no integer solutions

The question (a school competition problem): show that there are no integers `x, y` such that `x^2015 − y^2016 = 2115`. The proof works modulo `31`.

Source: https://math.stackexchange.com/questions/1433178
-/

namespace OMA.S_mse_1433178

theorem main : ¬ ∃ x y : ℤ, x ^ 2015 - y ^ 2016 = 2115 := by
  sorry

end OMA.S_mse_1433178

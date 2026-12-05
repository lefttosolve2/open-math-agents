import Mathlib

/-!
# 2^29 has exactly 9 distinct digits

The question asks for a way to show that `2^29 = 536870912` has exactly 9 distinct decimal digits.
Formalized here: the set of decimal digits of `2^29` has 9 elements.

Source: https://math.stackexchange.com/questions/3593173
-/

namespace OMA.S_mse_3593173

theorem main : (Nat.digits 10 (2 ^ 29)).toFinset.card = 9 := by
  sorry

end OMA.S_mse_3593173

import Mathlib

/-!
# The operation x * y = xy - x - y + c is associative only for c = 2

The question asks for the value of `c` that makes `x * y = xy − x − y + c` associative on the integers.
Formalized here: for an integer `c`, the operation is associative iff `c = 2`.

Source: https://math.stackexchange.com/questions/1181455
-/

namespace OMA.S_mse_1181455

theorem main : ∀ c : ℤ, (∀ x y z : ℤ, (x * y - x - y + c) * z - (x * y - x - y + c) - z + c =
    x * (y * z - y - z + c) - x - (y * z - y - z + c) + c) ↔ c = 2 := by
  sorry

end OMA.S_mse_1181455

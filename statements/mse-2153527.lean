import Mathlib

/-!
# If 9n^2 = a^2 + b^2 then a and b are multiples of 3

The question asks for a proof that if `9n^2 = a^2 + b^2` then `a` and `b` are multiples of `3`.
Formalized here: that statement for integers.

Source: https://math.stackexchange.com/questions/2153527
-/

namespace OMA.S_mse_2153527

theorem main : ∀ n a b : ℤ, 9 * n ^ 2 = a ^ 2 + b ^ 2 → 3 ∣ a ∧ 3 ∣ b := by
  sorry

end OMA.S_mse_2153527

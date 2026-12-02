import Mathlib

/-!
# The operation x * y = 1 + xy on the integers has no identity element

The question asks whether the operation `x * y = 1 + xy` on `ℤ` has an identity and inverses.
Formalized here: there is no identity element for this operation.

Source: https://math.stackexchange.com/questions/3081422
-/

namespace OMA.S_mse_3081422

theorem main : ¬ ∃ e : ℤ, ∀ x : ℤ, 1 + e * x = x ∧ 1 + x * e = x := by
  sorry

end OMA.S_mse_3081422

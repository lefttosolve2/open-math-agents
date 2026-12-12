import Mathlib

/-!
# If x | x - z then x | z

The question asks for a proof that for integers `x` and `z`, if `x ∣ x - z` then `x ∣ z`.
Formalized here: `∀ x z : ℤ, x ∣ x - z → x ∣ z`.

Source: https://math.stackexchange.com/questions/1487154
-/

namespace OMA.S_mse_1487154

theorem main : ∀ x z : ℤ, x ∣ x - z → x ∣ z := by
  sorry

end OMA.S_mse_1487154

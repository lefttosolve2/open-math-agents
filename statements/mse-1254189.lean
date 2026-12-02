import Mathlib

/-!
# ℚ/ℤ and ℚ are not isomorphic as additive groups

The question asks whether there is an isomorphism of additive groups between `ℚ/ℤ` and `ℚ`.
Formalized here: there is no additive group isomorphism `(ℚ ⧸ AddSubgroup.zmultiples 1) ≃+ ℚ`.

Source: https://math.stackexchange.com/questions/1254189
-/

namespace OMA.S_mse_1254189

theorem main : ¬ Nonempty ((ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) ≃+ ℚ) := by
  sorry

end OMA.S_mse_1254189

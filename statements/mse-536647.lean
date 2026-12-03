import Mathlib

/-!
# Z_3 x Z_4 is isomorphic to Z_12

The question asks how to show that `ℤ₃ × ℤ₄` is isomorphic to `ℤ₁₂`.
Formalized here: there is an additive group isomorphism `ZMod 3 × ZMod 4 ≃+ ZMod 12`.

Source: https://math.stackexchange.com/questions/536647
-/

namespace OMA.S_mse_536647

theorem main : Nonempty ((ZMod 3 × ZMod 4) ≃+ ZMod 12) := by
  sorry

end OMA.S_mse_536647

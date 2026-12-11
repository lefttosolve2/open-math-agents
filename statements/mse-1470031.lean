import Mathlib

/-!
# C3 x C3 is not isomorphic to C9

The question asks for a proof that `C₃ × C₃` is not isomorphic to `C₉`.
Formalized here: there is no additive isomorphism `ZMod 3 × ZMod 3 ≃+ ZMod 9`.

Source: https://math.stackexchange.com/questions/1470031
-/

namespace OMA.S_mse_1470031

theorem main : ¬ Nonempty (ZMod 3 × ZMod 3 ≃+ ZMod 9) := by
  sorry

end OMA.S_mse_1470031

import Mathlib

/-!
# U(8) is not isomorphic to ℤ₄

The question: prove or disprove `U(8) ≅ Z₄`. It is false. Formalized with `U(8)` as the unit group `(ZMod 8)ˣ` and `Z₄` as `ZMod 4` written multiplicatively. Every unit mod 8 squares to `1`, but the generator of `ℤ₄` does not.

Source: https://math.stackexchange.com/questions/2230029
-/

namespace OMA.S_mse_2230029

theorem main : IsEmpty ((ZMod 8)ˣ ≃* Multiplicative (ZMod 4)) := by
  sorry

end OMA.S_mse_2230029

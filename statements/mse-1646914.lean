import Mathlib

/-!
# In U(55) the map x ↦ x³ is injective

The question asks to show that the map `x ↦ x³` on the unit group `U(55)` is injective (as part of showing it is an isomorphism).
Formalized here on `(ZMod 55)ˣ`.

Source: https://math.stackexchange.com/questions/1646914
-/

namespace OMA.S_mse_1646914

theorem main : ∀ x y : (ZMod 55)ˣ, x ^ 3 = y ^ 3 → x = y := by
  sorry

end OMA.S_mse_1646914

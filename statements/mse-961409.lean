import Mathlib

/-!
# Aut(Q) is trivial

The question asks how to show that the group of field automorphisms of `ℚ` is trivial.
Formalized here: every ring automorphism `f : ℚ ≃+* ℚ` equals the identity `RingEquiv.refl ℚ`.

Source: https://math.stackexchange.com/questions/961409
-/

namespace OMA.S_mse_961409

theorem main : ∀ f : ℚ ≃+* ℚ, f = RingEquiv.refl ℚ := by
  sorry

end OMA.S_mse_961409

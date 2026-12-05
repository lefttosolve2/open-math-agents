import Mathlib

/-!
# Z is not isomorphic to any proper subring of itself

The question asks to show that the ring `ℤ` is not isomorphic to any proper subring of itself.
Formalized here: for every subring `S` of `ℤ`, if there is a ring isomorphism `ℤ ≃+* S` then `S = ⊤`.

Source: https://math.stackexchange.com/questions/1091055
-/

namespace OMA.S_mse_1091055

theorem main : ∀ S : Subring ℤ, Nonempty (ℤ ≃+* S) → S = ⊤ := by
  sorry

end OMA.S_mse_1091055

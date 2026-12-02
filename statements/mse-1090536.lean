import Mathlib

/-!
# Z_9 is not a homomorphic image of Z_3 x Z_3

The question asks for a proof that `Z_9` is not the homomorphic image of `Z_3 × Z_3`.
Formalized here: no additive homomorphism `Z_3 × Z_3 → Z_9` is surjective.

Source: https://math.stackexchange.com/questions/1090536
-/

namespace OMA.S_mse_1090536

theorem main : ∀ f : ZMod 3 × ZMod 3 →+ ZMod 9, ¬ Function.Surjective f := by
  sorry

end OMA.S_mse_1090536

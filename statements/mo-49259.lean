import Mathlib

namespace OMA.S_mo_49259

/-!
MathOverflow 49259: When is the product of two ideals equal to their intersection?
https://mathoverflow.net/questions/49259

In any commutative ring `R`, if two ideals `I` and `J` are comaximal (`I ⊔ J = ⊤`),
then their product equals their intersection: `I * J = I ⊓ J`.
-/

theorem main :
    ∀ (R : Type*) [CommRing R] (I J : Ideal R),
      I ⊔ J = ⊤ → I * J = I ⊓ J := by
  sorry

end OMA.S_mo_49259

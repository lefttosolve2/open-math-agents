import Mathlib

/-!
# When do all annihilators of primitive idempotents intersect in {0}?

Source: https://mathoverflow.net/questions/227785

The question asks for which (commutative) rings `R` an element `a` is zero as soon as
`e * a = 0` for every primitive idempotent `e`, and suggests that this might always hold.
An idempotent `e` is primitive when it is nonzero and is not the sum of two nonzero
orthogonal idempotents. This file states that the property does not hold for every
commutative ring.
-/

namespace OMA.S_mo_227785

theorem main : ¬ ∀ (R : Type) [CommRing R] (a : R),
    (∀ e : R, IsIdempotentElem e → e ≠ 0 →
      (∀ f g : R, IsIdempotentElem f → IsIdempotentElem g → f * g = 0 → e = f + g →
        f = 0 ∨ g = 0) →
      e * a = 0) →
    a = 0 := by
  sorry

end OMA.S_mo_227785

import Mathlib

namespace OMA.S_mo_27971

/-!
MathOverflow 27971: Cayley's Theorem for rings
https://mathoverflow.net/questions/27971

Every unital ring `R` embeds as a subring into the endomorphism ring `AddMonoid.End R`
of its underlying additive abelian group via left multiplication.
-/

theorem main :
    ∀ (R : Type*) [Ring R],
      ∃ f : R →+* AddMonoid.End R, Function.Injective f := by
  sorry

end OMA.S_mo_27971

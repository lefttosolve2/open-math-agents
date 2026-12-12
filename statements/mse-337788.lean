import Mathlib

/-!
# An ideal I is maximal iff R/I is a field

The question asks for a proof that an ideal `I` of a commutative ring `R` is maximal iff `R/I` is a field.
Formalized here: that equivalence.

Source: https://math.stackexchange.com/questions/337788
-/

namespace OMA.S_mse_337788

theorem main : ∀ (R : Type) [CommRing R] (I : Ideal R), I.IsMaximal ↔ IsField (R ⧸ I) := by
  sorry

end OMA.S_mse_337788

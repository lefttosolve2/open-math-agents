import Mathlib

/-!
# The algebraic integers form a ring

The question asks for a proof that the set of algebraic integers is a ring.
Formalized here: for a commutative ring `S` over a commutative ring `R`, the elements of `S` integral over `R`
form a subring.

Source: https://math.stackexchange.com/questions/2133205
-/

namespace OMA.S_mse_2133205

theorem main : ∀ (R S : Type) [CommRing R] [CommRing S] [Algebra R S],
    ∃ T : Subring S, ∀ x, x ∈ T ↔ IsIntegral R x := by
  sorry

end OMA.S_mse_2133205

import Mathlib

/-!
# Converse to the Hilbert basis theorem

The question asks for a proof of the converse of the Hilbert basis theorem: if the polynomial ring `R[x]` is Noetherian then `R` is Noetherian.
Formalized here: for every commutative ring `R`, if `R[X]` is a Noetherian ring then `R` is a Noetherian ring.

Source: https://math.stackexchange.com/questions/240555
-/

namespace OMA.S_mse_240555

theorem main : ∀ (R : Type) [CommRing R], IsNoetherianRing (Polynomial R) → IsNoetherianRing R := by
  sorry

end OMA.S_mse_240555

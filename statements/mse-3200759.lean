import Mathlib

/-!
# Noetherian Laurent polynomials force Noetherian polynomials

The question asks whether R[t] must be Noetherian when R is a commutative ring with identity and R[t, t⁻¹] is Noetherian.
Formalized here: for every commutative ring R, if the Laurent polynomial ring over R is Noetherian then the polynomial ring R[X] is Noetherian.

Source: https://math.stackexchange.com/questions/3200759
-/

namespace OMA.S_mse_3200759

theorem main : ∀ (R : Type) [CommRing R], IsNoetherianRing (LaurentPolynomial R) → IsNoetherianRing (Polynomial R) := by
  sorry

end OMA.S_mse_3200759

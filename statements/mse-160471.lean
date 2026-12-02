import Mathlib

/-!
# A power series with unit constant term is a unit

The question asks for a proof that if `a₀` is a unit then `∑ aₖ xᵏ` is a unit in `R[[x]]`.
Formalized here: a power series over a commutative ring whose constant coefficient is a unit is a unit.

Source: https://math.stackexchange.com/questions/160471
-/

namespace OMA.S_mse_160471

theorem main : ∀ (R : Type) [CommRing R] (f : PowerSeries R), IsUnit (PowerSeries.constantCoeff f) → IsUnit f := by
  sorry

end OMA.S_mse_160471

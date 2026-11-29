import Mathlib

namespace OMA.S_mo_173369

/-- Over a commutative Noetherian coefficient ring, the formal power series
ring is flat over the polynomial ring via the natural inclusion. -/
theorem main : ∀ (R : Type) [CommRing R] [IsNoetherianRing R],
    Module.Flat (Polynomial R) (PowerSeries R) := by
  sorry

end OMA.S_mo_173369

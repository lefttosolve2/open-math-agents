import Mathlib

namespace OMA.S_mo_222923

/-- Hilbert's Basis Theorem: if `R` is a commutative Noetherian ring, then the polynomial ring
`R[X]` is also Noetherian. -/
theorem main :
    ∀ (R : Type) [CommRing R] [IsNoetherianRing R], IsNoetherianRing (Polynomial R) := by
  sorry

end OMA.S_mo_222923

import Mathlib

open MvPolynomial

namespace OMA.S_mo_321146

/-- Over an integral domain, two linearly independent homogeneous polynomials
of the same positive degree are algebraically independent. This includes
partitioned homogeneous polynomials over the integers. -/
theorem main :
    ∀ (R : Type) [CommRing R] [IsDomain R] (n d : ℕ) (f g : MvPolynomial (Fin n) R),
      0 < d → f.IsHomogeneous d → g.IsHomogeneous d →
      (∀ a b : R, a • f + b • g = 0 → a = 0 ∧ b = 0) →
      AlgebraicIndependent R (![f, g] : Fin 2 → MvPolynomial (Fin n) R) := by
  sorry

end OMA.S_mo_321146

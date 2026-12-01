import Mathlib

namespace OMA.S_mo_156682

/-- MathOverflow 156682 asks whether a finite simple group can contain an
element of order eight whose square is conjugate to its inverse, even though
the element is not conjugate to its third, fifth, or seventh power. -/
theorem main :
    ∃ (G : Type) (_ : Group G), Finite G ∧ IsSimpleGroup G ∧
      ∃ x : G, orderOf x = 8 ∧ IsConj (x ^ 2) ((x ^ 2)⁻¹) ∧
        ¬ IsConj x (x ^ 3) ∧ ¬ IsConj x (x ^ 5) ∧ ¬ IsConj x (x ^ 7) := by
  sorry

end OMA.S_mo_156682

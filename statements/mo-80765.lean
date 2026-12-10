import Mathlib

namespace OMA.S_mo_80765

/-- Existence of a Hamel basis: every vector space `V` over a division ring `K` has a
linearly independent spanning set. -/
theorem main :
    ∀ (K V : Type) [DivisionRing K] [AddCommGroup V] [Module K V],
      ∃ b : Set V, Submodule.span K b = ⊤ ∧ LinearIndependent K ((↑) : b → V) := by
  sorry

end OMA.S_mo_80765

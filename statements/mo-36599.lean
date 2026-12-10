import Mathlib

namespace OMA.S_mo_36599

/-- Riesz Representation Theorem for real Hilbert spaces: every continuous linear functional
`f : StrongDual ℝ E` is uniquely represented as `x ↦ ⟪y, x⟫` for some `y : E`. -/
theorem main :
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (f : StrongDual ℝ E), ∃! y : E, ∀ x : E, f x = inner ℝ y x := by
  sorry

end OMA.S_mo_36599

import Mathlib

namespace OMA.S_mo_10535

/-- The Fundamental Theorem of Algebra: every non-constant polynomial over `ℂ` has a complex root. -/
theorem main :
    ∀ f : Polynomial ℂ, 0 < f.degree → ∃ z : ℂ, f.IsRoot z := by
  sorry

end OMA.S_mo_10535

import Mathlib

namespace OMA.S_mo_116896

/-- Liouville's Theorem: every bounded entire function `f : ℂ → ℂ` is constant. -/
theorem main :
    ∀ (f : ℂ → ℂ), Differentiable ℂ f → Bornology.IsBounded (Set.range f) →
      ∀ z w : ℂ, f z = f w := by
  sorry

end OMA.S_mo_116896

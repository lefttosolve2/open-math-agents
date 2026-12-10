import Mathlib

namespace OMA.S_mo_457812

/-- Mean Value Theorem: if `f : ℝ → ℝ` is continuous on `[a, b]` and differentiable on `(a, b)`
with `a < b`, then there exists `c ∈ (a, b)` such that `deriv f c = (f b - f a) / (b - a)`. -/
theorem main :
    ∀ (f : ℝ → ℝ) {a b : ℝ},
      a < b → ContinuousOn f (Set.Icc a b) → DifferentiableOn ℝ f (Set.Ioo a b) →
      ∃ c ∈ Set.Ioo a b, deriv f c = (f b - f a) / (b - a) := by
  sorry

end OMA.S_mo_457812

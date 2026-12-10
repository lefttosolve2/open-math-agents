import Mathlib

namespace OMA.S_mo_412008

/-- Cauchy's Mean Value Theorem: if `f` and `g` are continuous on `[a, b]` and differentiable
on `(a, b)` with `a < b`, then there exists `c ∈ (a, b)` such that
`(g b - g a) * deriv f c = (f b - f a) * deriv g c`. -/
theorem main :
    ∀ {f g : ℝ → ℝ} {a b : ℝ},
      a < b →
      ContinuousOn f (Set.Icc a b) → DifferentiableOn ℝ f (Set.Ioo a b) →
      ContinuousOn g (Set.Icc a b) → DifferentiableOn ℝ g (Set.Ioo a b) →
      ∃ c ∈ Set.Ioo a b, (g b - g a) * deriv f c = (f b - f a) * deriv g c := by
  sorry

end OMA.S_mo_412008

import Mathlib

namespace OMA.S_mo_464684

/-- Rolle's Theorem: if `f : ℝ → ℝ` is continuous on `[a, b]` with `a < b` and `f a = f b`,
then there exists `c ∈ (a, b)` such that `deriv f c = 0`. -/
theorem main :
    ∀ {f : ℝ → ℝ} {a b : ℝ},
      a < b → ContinuousOn f (Set.Icc a b) → f a = f b →
        ∃ c ∈ Set.Ioo a b, deriv f c = 0 := by
  sorry

end OMA.S_mo_464684

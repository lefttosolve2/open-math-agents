import Mathlib

namespace OMA.S_mo_253059

/-- Intermediate Value Theorem: if `f : ℝ → ℝ` is continuous on `[a, b]` with `a ≤ b`,
then every value `y` between `f a` and `f b` is attained at some `x ∈ [a, b]`. -/
theorem main :
    ∀ {f : ℝ → ℝ} {a b y : ℝ},
      a ≤ b → ContinuousOn f (Set.Icc a b) → y ∈ Set.Icc (f a) (f b) →
        ∃ x ∈ Set.Icc a b, f x = y := by
  sorry

end OMA.S_mo_253059

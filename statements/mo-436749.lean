import Mathlib

namespace OMA.S_mo_436749

/-- Intermediate Value Theorem on `[0, 1]`: every continuous function `f : ℝ → ℝ` on `[0, 1]`
with `f 0 ≤ 0 ≤ f 1` has a zero in `[0, 1]`. -/
theorem main :
    ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) → f 0 ≤ 0 → 0 ≤ f 1 →
      ∃ t ∈ Set.Icc (0 : ℝ) 1, f t = 0 := by
  sorry

end OMA.S_mo_436749

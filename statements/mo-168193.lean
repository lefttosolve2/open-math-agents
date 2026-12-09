import Mathlib
open scoped ContDiff

theorem main : ∀ f : SchwartzMap ℝ ℂ, ∃ F : ℝ → ℂ, ContDiff ℝ ∞ F ∧
    (∀ (x : ℝ) (g : SchwartzMap ℝ ℂ), (∀ y, g y = f (x - y)) →
      F x = TemperedDistribution.delta (0 : ℝ) g) ∧
    ∀ n : ℕ, ∃ C α : ℝ, 0 < α ∧ ∀ t : ℝ, ‖iteratedDeriv n F t‖ ≤ C / (1 + |t| ^ α) := by
  sorry
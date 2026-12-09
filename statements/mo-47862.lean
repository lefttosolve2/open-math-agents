import Mathlib
open Real Set

theorem main (f : ℝ → ℝ)
    (hf : ∀ x, f x = -2 * cos (√2 * arccos ((x - 1) / 2)) + 1) :
    ContinuousOn f (Icc (-1) 3) ∧
    (∀ x ∈ Icc (-1 : ℝ) 3, f x ∈ Icc (-1 : ℝ) 3) ∧
    (∀ x ∈ Icc (-1 : ℝ) 3, arccos ((x - 1) / 2) ≤ π / √2 →
      f (f x) = 1 - 2 * cos (√2 * π - 2 * arccos ((x - 1) / 2))) := by
  sorry
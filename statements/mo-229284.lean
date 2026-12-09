import Mathlib

theorem main : ∃ (a : ℝ) (N : ℕ), 0 < a ∧ a < 2 * Real.pi ∧
    (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ t in (0:ℝ)..(2 * Real.pi),
          (((if t ≤ a then (1:ℝ) else -1 : ℝ)) : ℂ) * Complex.exp (-(n : ℂ) * Complex.I * (t : ℂ))) *
        Complex.exp ((n : ℂ) * Complex.I * (a : ℂ))) ≠ 0 := by sorry
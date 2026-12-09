import OMAStatements.S_mse_3252316
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3252316.main := by
  intro θ hθ n _
  have key : ∀ m : ℕ, 2 * Real.sin θ * ∑ r ∈ Finset.Icc (1 : ℕ) m, Real.cos ((2 * (r : ℝ) - 1) * θ) = Real.sin (2 * m * θ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
      have h1 : Real.sin (2 * ((m + 1 : ℕ) : ℝ) * θ) = Real.sin ((2 * m * θ + θ) + θ) := by
        congr 1
        push_cast
        ring
      have h2 : Real.cos ((2 * ((m + 1 : ℕ) : ℝ) - 1) * θ) = Real.cos (2 * m * θ + θ) := by
        congr 1
        push_cast
        ring
      have h3 : Real.sin (2 * (m : ℝ) * θ) = Real.sin ((2 * m * θ + θ) - θ) := by
        congr 1
        ring
      rw [h1, h2, h3, Real.sin_add, Real.sin_sub]
      ring
  rw [eq_div_iff (mul_ne_zero two_ne_zero hθ)]
  linear_combination key n

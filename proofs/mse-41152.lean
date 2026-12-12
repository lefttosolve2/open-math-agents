import OMAStatements.S_mse_41152
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_41152.main := by
  intro x
  constructor
  · intro h
    have h1 : 0 ≤ x - 1 := by
      rw [← h]
      exact Real.sqrt_nonneg _
    have h2 : 0 ≤ x + 5 := by linarith
    have h3 : x + 5 = (x - 1) ^ 2 := by rw [← h, Real.sq_sqrt h2]
    have h4 : (x - 4) * (x + 1) = 0 := by linear_combination -h3
    rcases mul_eq_zero.mp h4 with h5 | h5
    · linarith
    · linarith
  · rintro rfl
    rw [show (4 : ℝ) + 5 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num

import OMAStatements.S_mse_400153
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_400153.main := by
  intro s h1 h2
  have hu := Real.sq_sqrt (show 0 ≤ s + 13 by linarith)
  have hv := Real.sq_sqrt (show 0 ≤ 7 - s by linarith)
  have hu0 := Real.sqrt_nonneg (s + 13)
  constructor
  · intro h
    have hv' : Real.sqrt (7 - s) = Real.sqrt (s + 13) - 2 := by linarith
    rw [hv'] at hv
    have key : (Real.sqrt (s + 13) - 4) * (Real.sqrt (s + 13) + 2) = 0 := by nlinarith
    rcases mul_eq_zero.mp key with h3 | h3
    · have h4 : Real.sqrt (s + 13) = 4 := by linarith
      rw [h4] at hu
      linarith
    · linarith
  · rintro rfl
    rw [show (3 : ℝ) + 13 = 4 ^ 2 by norm_num, show (7 : ℝ) - 3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
    norm_num

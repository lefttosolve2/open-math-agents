import OMAStatements.S_mse_3052746
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3052746.main := by
  intro x
  constructor
  · intro h
    have hx : 0 ≤ x := by
      have := Real.sqrt_nonneg (x + 3)
      linarith
    have hsq : (2 * x) ^ 2 = x + 3 := by
      rw [h, Real.sq_sqrt (show (0 : ℝ) ≤ x + 3 by linarith)]
    have hf : (x - 1) * (4 * x + 3) = 0 := by linear_combination hsq
    rcases mul_eq_zero.1 hf with h1 | h1
    · linarith
    · linarith
  · rintro rfl
    rw [show (1 : ℝ) + 3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num

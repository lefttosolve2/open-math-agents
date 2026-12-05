import OMAStatements.S_mse_869063
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_869063.main := by
  intro a b
  rw [norm_mul]
  have hb : ‖(starRingEnd ℂ) b‖ = ‖b‖ := by simp
  rw [hb]
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b]

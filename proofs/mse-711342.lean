import OMAStatements.S_mse_711342
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_711342.main := by
  intro n A h
  rw [Matrix.isUnit_iff_isUnit_det] at h ⊢
  rw [Matrix.det_pow] at h
  exact (isUnit_pow_iff (by norm_num)).mp h

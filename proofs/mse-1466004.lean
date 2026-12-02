import OMAStatements.S_mse_1466004
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1466004.main := by
  intro x hx
  have hx0 : (0 : ℝ) < x := by linarith
  refine ⟨?_, Real.log_le_sub_one_of_pos hx0⟩
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx0)
  rw [Real.log_inv] at h
  have e : (x - 1) / x = 1 - x⁻¹ := by field_simp
  rw [e]
  linarith

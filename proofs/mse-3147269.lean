import OMAStatements.S_mse_3147269
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3147269.main := by
  intro x hx
  have h1 : (0 : ℝ) < 1 + x := by linarith
  rw [← Real.log_div h1.ne' hx.ne']
  have hy : 0 < (1 + x) / x := div_pos h1 hx
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos hy
    have e : 1 - ((1 + x) / x)⁻¹ = 1 / (x + 1) := by
      field_simp
      ring
    linarith
  · have h := Real.log_le_sub_one_of_pos hy
    have e : (1 + x) / x - 1 = 1 / x := by
      field_simp
      ring
    linarith

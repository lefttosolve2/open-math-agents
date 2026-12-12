import OMAStatements.S_mse_4430961
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4430961.main := by
  intro n a b γ h0 h1
  have hg : (1 : ℝ) - γ ≠ 0 := ne_of_gt (by linarith)
  have hp : (0 : ℝ) < 1 / (1 - γ) := div_pos one_pos (by linarith)
  rw [norm_add_sq_real, norm_add_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs, abs_of_pos hp]
  field_simp
  ring

import OMAStatements.S_mse_3328422
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3328422.main := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  rw [abs_lt]
  constructor <;> first | linarith | (norm_num at h1 h2 ⊢; linarith)

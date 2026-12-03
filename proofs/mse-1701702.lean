import OMAStatements.S_mse_1701702
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1701702.main := by
  simp [Matrix.det_fin_three]
  all_goals norm_num

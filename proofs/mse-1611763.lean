import OMAStatements.S_mse_1611763
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1611763.main := by
  refine ⟨1093, by norm_num, ?_⟩
  first | decide +kernel | norm_num

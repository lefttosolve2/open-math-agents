import OMAStatements.S_mse_3593173
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3593173.main := by
  first
    | (norm_num; done)
    | (norm_num; decide)
    | (simp; decide)
    | decide +kernel

import OMAStatements.S_mse_1421476
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1421476.main := by
  first | decide | norm_num [Nat.choose]

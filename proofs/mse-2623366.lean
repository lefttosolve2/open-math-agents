import OMAStatements.S_mse_2623366
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2623366.main := by
  first
    | decide +kernel
    | norm_num [Nat.factorial]

import OMAStatements.S_mse_3492776
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3492776.main := by
  first | decide +kernel | norm_num [Int.dvd_iff_emod_eq_zero]

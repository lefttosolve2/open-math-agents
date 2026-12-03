import OMAStatements.S_mse_980978
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_980978.main := by
  intro d y h
  exact (Nat.pow_dvd_pow_iff (by norm_num)).mp h

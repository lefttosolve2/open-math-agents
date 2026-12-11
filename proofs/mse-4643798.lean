import OMAStatements.S_mse_4643798
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4643798.main := by
  intro x r s hx
  exact (Real.rpow_mul hx.le r s).symm

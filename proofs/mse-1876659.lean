import OMAStatements.S_mse_1876659
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1876659.main := by
  intro A B h
  have ht := congrArg Matrix.trace h
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, Matrix.trace_fin_three_of] at ht
  norm_num at ht

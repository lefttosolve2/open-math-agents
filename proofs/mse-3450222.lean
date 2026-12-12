import OMAStatements.S_mse_3450222
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3450222.main := by
  refine ⟨Real.log, fun a b ha hb => Real.log_mul ha.ne' hb.ne', 2, by norm_num, ?_⟩
  exact (Real.log_pos (by norm_num)).ne'

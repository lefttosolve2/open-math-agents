import OMAStatements.S_mse_1277569
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1277569.main := by
  exact Cardinal.eq.1 (by first | (rw [Cardinal.mk_prod]; simp [Cardinal.mk_real]) | simp [Cardinal.mk_real, Cardinal.mk_prod])

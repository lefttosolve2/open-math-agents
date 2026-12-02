import OMAStatements.S_mse_71889
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_71889.main := by
  exact Cardinal.eq.mp (by simp [Cardinal.mk_prod, Cardinal.mk_real, Cardinal.continuum_mul_self])

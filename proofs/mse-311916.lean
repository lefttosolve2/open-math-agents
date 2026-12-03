import OMAStatements.S_mse_311916
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_311916.main := by
  intro K V _ _ _ v hv
  by_contra h
  push_neg at h
  exact hv ((Module.forall_dual_apply_eq_zero_iff K v).1 h)

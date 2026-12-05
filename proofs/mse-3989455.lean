import OMAStatements.S_mse_3989455
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3989455.main := by
  first
    | (rw [Cardinal.mk_real, Cardinal.mk_set, Cardinal.mk_nat, Cardinal.two_power_aleph0]; try exact le_rfl)
    | (simp [Cardinal.mk_real])

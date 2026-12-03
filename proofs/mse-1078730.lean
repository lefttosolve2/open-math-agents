import OMAStatements.S_mse_1078730
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1078730.main := by
  intro a x h
  have h' : x - a ≠ 0 := sub_ne_zero.mpr h
  rw [div_eq_iff h']
  ring

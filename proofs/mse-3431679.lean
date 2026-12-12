import OMAStatements.S_mse_3431679
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3431679.main := by
  intro a s h
  exact (summable_nat_add_iff s).mpr h

import OMAStatements.S_mse_1468612
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1468612.main := by
  intro x
  rw [Real.arccos_eq_pi_div_two_sub_arcsin]
  ring

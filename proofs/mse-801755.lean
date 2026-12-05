import OMAStatements.S_mse_801755
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_801755.main := by
  intro x
  have h : 3 * Real.pi / 2 - x = (Real.pi / 2 - x) + Real.pi := by ring
  rw [h, Real.sin_add_pi, Real.sin_pi_div_two_sub]

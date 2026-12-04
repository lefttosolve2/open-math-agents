import OMAStatements.S_mse_301029
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_301029.main := by
  intro x
  rw [Real.cos_sq]
  have h : 2 * (Real.pi / 4 - x / 2) = Real.pi / 2 - x := by ring
  rw [h, Real.cos_pi_div_two_sub]
  ring

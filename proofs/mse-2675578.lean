import OMAStatements.S_mse_2675578
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2675578.main := by
  intro A B C h
  rw [show B = Real.pi - (A + C) by linarith, Real.cos_pi_sub, Real.cos_add]
  ring

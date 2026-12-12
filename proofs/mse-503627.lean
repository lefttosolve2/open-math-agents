import OMAStatements.S_mse_503627
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_503627.main := by
  intro G _ a b c
  first
    | ac_rfl
    | simp only [mul_comm, mul_left_comm, mul_assoc]

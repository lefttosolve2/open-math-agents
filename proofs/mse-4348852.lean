import OMAStatements.S_mse_4348852
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4348852.main := by
  intro a b c h
  have hc : c = -a - b := by linarith
  subst hc
  constructor <;> ring

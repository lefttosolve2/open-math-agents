import OMAStatements.S_mse_2930233
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2930233.main := by
  intro a b c h
  have hc : c = -a - b := by linarith
  subst hc
  nlinarith [sq_nonneg ((a - b) * (2 * a + b) * (a + 2 * b))]

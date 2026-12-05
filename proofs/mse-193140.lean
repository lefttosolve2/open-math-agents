import OMAStatements.S_mse_193140
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_193140.main := by
  intro a b c ha hb hc h
  have hc' : c = 3 - a - b := by linarith
  subst hc'
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b - 2), sq_nonneg (a - 1), sq_nonneg (b - 1)]

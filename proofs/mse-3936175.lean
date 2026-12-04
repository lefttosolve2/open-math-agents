import OMAStatements.S_mse_3936175
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3936175.main := by
  intro a b c d h1 h2
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2.le)]

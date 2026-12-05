import OMAStatements.S_mse_9879
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_9879.main := by
  intro a ha ha1
  have hs := Real.sq_sqrt ha.le
  have hp := Real.sqrt_pos.mpr ha
  have h1 : Real.sqrt a < 1 := by nlinarith
  nlinarith [mul_pos hp (sub_pos.mpr h1)]

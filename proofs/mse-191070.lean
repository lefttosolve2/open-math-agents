import OMAStatements.S_mse_191070
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_191070.main := by
  intro a ha
  nlinarith [Real.sq_sqrt ha, sq_nonneg (Real.sqrt a - 1)]

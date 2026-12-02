import OMAStatements.S_mse_375260
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_375260.main := by
  intro a b ha1 ha2 hb1 hb2
  have hu : Real.sqrt (1 - b ^ 2) ^ 2 = 1 - b ^ 2 := Real.sq_sqrt (by nlinarith)
  have hv : Real.sqrt (1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  generalize Real.sqrt (1 - b ^ 2) = u at *
  generalize Real.sqrt (1 - a ^ 2) = v at *
  have key : 1 - (a * u + b * v) ^ 2 = (a * b - u * v) ^ 2 := by
    linear_combination (-1) * hu + (-(b ^ 2 + u ^ 2)) * hv
  by_contra hcon
  push_neg at hcon
  nlinarith [sq_nonneg (a * b - u * v)]

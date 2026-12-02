import OMAStatements.S_mse_1822837
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1822837.main := by
  intro m n hm hn
  exact ArithmeticFunction.cardFactors_mul hm hn

import OMAStatements.S_mse_4872625
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4872625.main := by
  intro a b h
  have h' : (b - 1) ^ 2 ≤ 2 := by nlinarith [sq_nonneg a]
  have habs := abs_le.mp (Real.abs_le_sqrt h')
  constructor <;> linarith [habs.1, habs.2]

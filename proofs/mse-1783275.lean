import OMAStatements.S_mse_1783275
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1783275.main := by
  intro b c h
  have h1 := abs_le.mp (h 1 le_rfl (by norm_num))
  have h5 := abs_le.mp (h 5 (by norm_num) (by norm_num))
  have h9 := abs_le.mp (h 9 (by norm_num) le_rfl)
  constructor <;> nlinarith [h1.1, h1.2, h5.1, h5.2, h9.1, h9.2]

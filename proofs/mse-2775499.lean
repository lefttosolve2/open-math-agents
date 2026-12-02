import OMAStatements.S_mse_2775499
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2775499.main := by
  intro n h
  rcases (show n = 3 ∨ 4 ≤ n by omega) with rfl | h4
  · norm_num
  · nlinarith

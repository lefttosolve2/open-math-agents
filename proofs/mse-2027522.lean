import OMAStatements.S_mse_2027522
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2027522.main := by
  exact ⟨(10 ^ 100 - 1) / 3, by norm_num, by norm_num⟩

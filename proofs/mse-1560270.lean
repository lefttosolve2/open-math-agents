import OMAStatements.S_mse_1560270
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1560270.main := by
  intro h
  have h1 := h 11 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun r h1 h2 => by
    interval_cases r
    norm_num)
  norm_num at h1

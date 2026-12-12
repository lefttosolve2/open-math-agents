import OMAStatements.S_mse_952812
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_952812.main := by
  intro f n x a h1 h2
  have h3 := h1.trans (Polynomial.sub_dvd_eval_sub x a f)
  have h4 := dvd_sub h2 h3
  simpa using h4

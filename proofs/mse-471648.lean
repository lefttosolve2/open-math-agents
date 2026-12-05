import OMAStatements.S_mse_471648
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_471648.main := by
  have h := Nat.Prime.irrational_sqrt (show Nat.Prime 17 by norm_num)
  simpa using h

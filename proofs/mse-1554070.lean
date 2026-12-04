import OMAStatements.S_mse_1554070
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1554070.main := by
  have h := (irrational_sqrt_two.ratCast_mul (q := 5) (by norm_num)).natCast_add 3
  push_cast at h
  exact h

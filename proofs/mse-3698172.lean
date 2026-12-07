import OMAStatements.S_mse_3698172
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3698172.main := by
  have h1 : Real.arctan (1 / 2) + Real.arctan (1 / 2) = Real.arctan (4 / 3) := by
    rw [Real.arctan_add (by norm_num)]
    norm_num
  have h2 : Real.arctan (4 / 3) + Real.arctan (4 / 3) = Real.arctan (-(24 / 7)) + Real.pi := by
    rw [Real.arctan_add_eq_add_pi (by norm_num) (by norm_num)]
    norm_num
  rw [Real.arctan_neg] at h2
  linarith

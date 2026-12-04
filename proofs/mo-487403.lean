import OMAStatements.S_mo_487403
import Mathlib

open Real

theorem OMA.solution : type_of% @OMA.S_mo_487403.main := by
  have h₂ := arctan_inv_of_pos (show 0 < (2 : ℝ) by norm_num)
  have h₃ := arctan_inv_of_pos (show 0 < (3 : ℝ) by norm_num)
  have h₇ := arctan_inv_of_pos (show 0 < (7 : ℝ) by norm_num)
  have h23 : arctan 2 + arctan 3 = 3 * arctan 1 := by
    linarith [arctan_inv_2_add_arctan_inv_3, arctan_one]
  have h27 : arctan 7 = 2 * arctan 2 - arctan 1 := by
    linarith [two_mul_arctan_inv_2_sub_arctan_inv_7, arctan_one]
  rw [h27, show arctan 3 = 3 * arctan 1 - arctan 2 by linarith]
  ring

import OMAStatements.S_mo_487403
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_487403.main := by
  have h23 : Real.arctan 2 + Real.arctan 3 = Real.arctan (-1) + Real.pi := by
    rw [Real.arctan_add_eq_add_pi (by norm_num) (by norm_num)]; norm_num
  have h22 : Real.arctan 2 + Real.arctan 2 = Real.arctan (-4 / 3) + Real.pi := by
    rw [Real.arctan_add_eq_add_pi (by norm_num) (by norm_num)]; norm_num
  have h71 : Real.arctan 7 + Real.arctan 1 = Real.arctan (-4 / 3) + Real.pi := by
    rw [Real.arctan_add_eq_add_pi (by norm_num) (by norm_num)]; norm_num
  have h1 := Real.arctan_one
  have hm1 : Real.arctan (-1) = -(Real.pi / 4) := by rw [Real.arctan_neg, Real.arctan_one]
  have hy : Real.arctan 3 = 3 * Real.pi / 4 - Real.arctan 2 := by linarith
  have hz : Real.arctan 7 = 2 * Real.arctan 2 - Real.pi / 4 := by linarith
  rw [h1, hy, hz]
  ring

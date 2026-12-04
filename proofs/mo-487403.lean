import OMAStatements.S_mo_487403
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_487403.main := by
  have h1 : Real.arctan 1 = Real.pi / 4 := Real.arctan_one
  have hm1 : Real.arctan (-1) = -(Real.pi / 4) := by
    rw [Real.arctan_neg, Real.arctan_one]
  have h23 : Real.arctan 2 + Real.arctan 3 = -(Real.pi / 4) + Real.pi := by
    have h := Real.arctan_add_eq_add_pi (x := 2) (y := 3) (by norm_num) (by norm_num)
    have e : ((2 : ℝ) + 3) / (1 - 2 * 3) = -1 := by norm_num
    rw [e, hm1] at h
    exact h
  have h22 : Real.arctan 2 + Real.arctan 2 = Real.arctan (-4 / 3) + Real.pi := by
    have h := Real.arctan_add_eq_add_pi (x := 2) (y := 2) (by norm_num) (by norm_num)
    have e : ((2 : ℝ) + 2) / (1 - 2 * 2) = -4 / 3 := by norm_num
    rw [e] at h
    exact h
  have h71 : Real.arctan 7 + Real.arctan 1 = Real.arctan (-4 / 3) + Real.pi := by
    have h := Real.arctan_add_eq_add_pi (x := 7) (y := 1) (by norm_num) (by norm_num)
    have e : ((7 : ℝ) + 1) / (1 - 7 * 1) = -4 / 3 := by norm_num
    rw [e] at h
    exact h
  have h3 : Real.arctan 3 = 3 * (Real.pi / 4) - Real.arctan 2 := by linarith
  have h7 : Real.arctan 7 = 2 * Real.arctan 2 - Real.pi / 4 := by linarith
  rw [h1, h3, h7]
  ring

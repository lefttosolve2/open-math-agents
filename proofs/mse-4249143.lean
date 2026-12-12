import OMAStatements.S_mse_4249143
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4249143.main := by
  intro G _ a ha
  have h9 : a ^ 9 = 1 := by
    rw [← ha]
    exact pow_orderOf_eq_one a
  have h5 : (a ^ 2) ^ 5 = a := by
    rw [← pow_mul, show 2 * 5 = 9 + 1 from rfl, pow_succ, h9, one_mul]
  apply le_antisymm
  · rw [Subgroup.zpowers_le]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers a) 2
  · rw [Subgroup.zpowers_le]
    have h7 := Subgroup.pow_mem _ (Subgroup.mem_zpowers (a ^ 2)) 5
    rwa [h5] at h7

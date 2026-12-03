import OMAStatements.S_mo_224357
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_224357.main := by
  intro n a b ha hb σ
  have h := (ha.monovary hb).sum_mul_comp_perm_le_sum_mul (σ := σ)
  simpa [smul_eq_mul] using h


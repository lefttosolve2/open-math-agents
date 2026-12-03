import OMAStatements.S_mo_262133
import Mathlib

open OMA.S_mo_262133


theorem OMA.solution : type_of% @OMA.S_mo_262133.main := by
  intro N w t hN
  refine ⟨?_, by ring⟩
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

import OMAStatements.S_mo_262133
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_262133.main := by
  intro N w t hN
  refine ⟨?_, by ring⟩
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

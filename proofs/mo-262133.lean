import OMAStatements.S_mo_262133
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_262133.main := by
  intro N w t hN
  refine ⟨?_, by ring⟩
  have h : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

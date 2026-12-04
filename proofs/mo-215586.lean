import OMAStatements.S_mo_215586
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_215586.main := by

  intro n A B h
  have hA : A.det ≠ 0 := h.ne_zero
  rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  field_simp

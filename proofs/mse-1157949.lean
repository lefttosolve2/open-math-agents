import OMAStatements.S_mse_1157949
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1157949.main := by
  intro m hm
  have hm' : m ≠ 0 := hm.ne'
  have e : m + 4 / m ^ 2 - 3 = (m + 1) * (m - 2) ^ 2 / m ^ 2 := by
    first | (field_simp; ring) | field_simp
  have h : 0 ≤ (m + 1) * (m - 2) ^ 2 / m ^ 2 := by positivity
  linarith

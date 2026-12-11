import OMAStatements.S_mse_1176745
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1176745.main := by
  intro a b c hab hac hbc
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have e0 := congrFun hg 0
  have e1 := congrFun hg 1
  have e2 := congrFun hg 2
  simp [Fin.sum_univ_three] at e0 e1 e2
  have h0 : g 0 * ((a - b) * (a - c)) = 0 := by linear_combination e2 - (b + c) * e1 + b * c * e0
  have h1 : g 1 * ((b - a) * (b - c)) = 0 := by linear_combination e2 - (a + c) * e1 + a * c * e0
  have h2 : g 2 * ((c - a) * (c - b)) = 0 := by linear_combination e2 - (a + b) * e1 + a * b * e0
  have hg0 := (mul_eq_zero.mp h0).resolve_right (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac))
  have hg1 := (mul_eq_zero.mp h1).resolve_right (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hab)) (sub_ne_zero.mpr hbc))
  have hg2 := (mul_eq_zero.mp h2).resolve_right (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hac)) (sub_ne_zero.mpr (Ne.symm hbc)))
  intro i
  fin_cases i
  · exact hg0
  · exact hg1
  · exact hg2

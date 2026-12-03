import OMAStatements.S_mo_223840
import Mathlib

open OMA.S_mo_223840


theorem OMA.solution : type_of% @OMA.S_mo_223840.main := by
  intro n N ha M i j
  ext row col
  rw [Matrix.mul_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  show ∑ l, N i l row * N j col l = ∑ k, N i j k * N k col row
  rw [ha i j col row]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

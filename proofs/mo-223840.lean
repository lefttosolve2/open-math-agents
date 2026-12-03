import OMAStatements.S_mo_223840
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_223840.main := by
  intro n N ha M i j
  ext row col
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  dsimp only [M]
  rw [ha i j col row]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

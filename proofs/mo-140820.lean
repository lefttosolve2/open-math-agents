import OMAStatements.S_mo_140820
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_140820.main := by
  intro n A U hA hU
  have h := Matrix.add_mul_mul_inv_eq_sub A U (1 : Matrix (Fin 1) (Fin 1) ℝ) U.transpose hA isUnit_one
    (by rw [inv_one]; exact hU)
  rw [inv_one, Matrix.mul_one] at h
  exact h
